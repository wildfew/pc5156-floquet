# Local verification

The staged sources compiled on Windows with PowerShell 7.

Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)

Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

The generated module preserves the official definition statements and bodies verbatim and excludes the admitted affirmative theorem.

The following modules passed Lean kernel replay.

```text
replaying ChallengeDefinitions
replaying NegativeTarget
replaying NegativeReduction
replaying SupportWitness
replaying SupportAlgebra
replaying PropagatorBridge
replaying TangentWord
replaying SingleSitePauli
replaying PauliChain
replaying Witness
replaying OnSitePhase
replaying ObstructionBridge
replaying PeriodicSchedule
replaying ConcreteFamily
replaying Solution
```

Lean reported axiom dependencies for 47 declarations. See [the machine output](AXIOMS.txt).
