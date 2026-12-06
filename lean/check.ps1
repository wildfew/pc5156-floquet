#requires -Version 7.0

[CmdletBinding()]
param(
    [Parameter(Mandatory)]
    [string]$ChallengeFile,

    [Parameter(Mandatory)]
    [string]$MathlibPackages,

    [string]$LeanExe = 'lean',

    [string]$BuildRoot = [IO.Path]::GetTempPath(),

    [string[]]$Modules = @(
        'NegativeTarget'
        'NegativeReduction'
        'SupportWitness'
        'SupportAlgebra'
        'PropagatorBridge'
        'TangentWord'
        'SingleSitePauli'
        'PauliChain'
        'Witness'
        'OnSitePhase'
        'ObstructionBridge'
        'PeriodicSchedule'
        'ConcreteFamily'
        'Solution'
    ),

    [switch]$Replay
)

$ErrorActionPreference = 'Stop'
$challengePath = (Resolve-Path -LiteralPath $ChallengeFile).ProviderPath
$packageRoot = (Resolve-Path -LiteralPath $MathlibPackages).ProviderPath
$lean = (Get-Command -Name $LeanExe -CommandType Application | Select-Object -First 1).Source

foreach ($module in $Modules) {
    if ($module -cnotmatch '^[A-Za-z][A-Za-z0-9]*$') {
        throw "Invalid Lean module name '$module'."
    }
    if (-not (Test-Path -LiteralPath (Join-Path $PSScriptRoot "$module.lean") -PathType Leaf)) {
        throw "Missing source file '$module.lean' beside the checker."
    }
}

$mathlibBuild = Join-Path $packageRoot 'mathlib/.lake/build/lib/lean'
if (-not (Test-Path -LiteralPath $mathlibBuild -PathType Container)) {
    throw 'MathlibPackages must refer to the .lake/packages directory containing built Mathlib.'
}

$packageLibraries = Get-ChildItem -Directory -LiteralPath $packageRoot | ForEach-Object {
    $library = Join-Path $_.FullName '.lake/build/lib/lean'
    if (Test-Path -LiteralPath $library -PathType Container) { $library }
}

$checker = $null
if ($Replay) {
    # The sysroot locates the actual toolchain when lean was invoked through an elan shim.
    $leanPrefix = & $lean --print-prefix
    if ($LASTEXITCODE -ne 0 -or -not $leanPrefix) {
        throw 'Lean could not report its toolchain directory.'
    }
    $checkerName = if ($IsWindows) { 'leanchecker.exe' } else { 'leanchecker' }
    $checker = Join-Path $leanPrefix.Trim() "bin/$checkerName"
    if (-not (Test-Path -LiteralPath $checker -PathType Leaf)) {
        throw "Kernel replay requires '$checkerName' in the Lean toolchain's bin directory."
    }
}

# Keep the official definition statements and bodies verbatim and omit the admitted theorem.
$challengeText = [IO.File]::ReadAllText($challengePath)
if ($challengeText -cnotmatch '\Aimport Mathlib\r?\n') {
    throw 'Expected the official challenge file to begin with import Mathlib.'
}
$theoremStart = [regex]::Match(
    $challengeText, '(?m)^theorem sublinear_frequency_quasi_local_logarithm\b'
)
if (-not $theoremStart.Success) {
    throw 'The registered theorem was not found in the supplied challenge file.'
}
$imports = @(
    'public import Mathlib.Analysis.CStarAlgebra.Matrix'
    'public import Mathlib.Analysis.Normed.Algebra.Exponential'
    'public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic'
    'public import Mathlib.Analysis.Complex.Exponential'
) -join "`n"
$header = "module`n`n$imports`n`n@[expose] public section"
$originalImport = 'import Mathlib'
$definitionBodies = $challengeText.Substring($originalImport.Length, $theoremStart.Index - $originalImport.Length)

# Keep the generated ChallengeDefinitions module in a separate local build directory.
$buildParent = (Resolve-Path -LiteralPath $BuildRoot).ProviderPath
$build = Join-Path $buildParent "pc005156-$([guid]::NewGuid())"
New-Item -ItemType Directory -Path $build | Out-Null
$definitions = Join-Path $build 'ChallengeDefinitions.lean'
[IO.File]::WriteAllText($definitions, $header + $definitionBodies)

$savedLeanPath = $env:LEAN_PATH
$savedImportWorkers = $env:LEAN_IMPORT_WORKERS
try {
    $env:LEAN_PATH = (@($build) + $packageLibraries) -join [IO.Path]::PathSeparator
    $env:LEAN_IMPORT_WORKERS = '1'
    & $lean --version
    if ($LASTEXITCODE -ne 0) { throw 'Lean is unavailable.' }

    $definitionsOlean = Join-Path $build 'ChallengeDefinitions.olean'
    & $lean -j 1 "--root=$build" -o $definitionsOlean $definitions
    if ($LASTEXITCODE -ne 0) { throw 'Lean failed to check the challenge definitions.' }

    foreach ($module in $Modules) {
        $source = Join-Path $PSScriptRoot "$module.lean"
        $olean = Join-Path $build "$module.olean"
        & $lean -j 1 "--root=$PSScriptRoot" -o $olean $source
        if ($LASTEXITCODE -ne 0) { throw "Lean failed to check $module." }
    }

    if ($Replay) {
        foreach ($module in @('ChallengeDefinitions') + $Modules) {
            & $checker --verbose $module
            if ($LASTEXITCODE -ne 0) { throw "Lean kernel replay failed for $module." }
        }
    }

    Write-Output "Lean checked $($Modules -join ', '). Build artifacts are in $build."
} finally {
    $env:LEAN_PATH = $savedLeanPath
    $env:LEAN_IMPORT_WORKERS = $savedImportWorkers
}
