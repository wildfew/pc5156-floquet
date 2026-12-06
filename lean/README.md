# PC-005156 negative formalization

The Lean target is `¬ PC005156.UniformSublinearThreshold 2 2`. This fixed-dimension refutation implies the negation of the registered universal assertion. The official comparator registers the affirmative assertion. Official evaluation of the negative result requires a corresponding negative target.

## Reproduce the local check

Use PowerShell 7 with Lean 4.36.0 and built Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Supply your own copy of the official `Challenge.lean` and a Lean project's `.lake/packages` directory containing Mathlib and its built dependencies.

```powershell
& ./check.ps1 -ChallengeFile "/path/to/Challenge.lean" `
    -MathlibPackages "/path/to/project/.lake/packages" -Replay
```

The checker uses `lean` from `PATH` by default. Pass `-LeanExe` to select a specific Lean executable. Omit `-Replay` to compile without the additional `leanchecker` pass.

The checker reads the official file locally, preserves its definition statements and bodies, and excludes the admitted affirmative theorem from the generated module. It then builds the proof modules in dependency order through `Solution.lean`. Generated sources and objects go in a local temporary directory by default. Pass `-BuildRoot` to select a separate existing directory for the build.

## Validation

All 14 staged proof modules compiled and passed kernel replay, along with the generated definition module. Both final theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. See the [validation report](VALIDATION.md) and [Lean axiom output](AXIOMS.txt).
