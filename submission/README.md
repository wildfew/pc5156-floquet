# PC-005156 submission packet

Qiwei Zhang

## Result

The complete Lean proof establishes `¬ PC005156.UniformSublinearThreshold 2 2`. Two-level sites and a body bound of two suffice to refute the universal sublinear threshold under the official definitions. The [paper](../paper.md) also proves the sharp worst-case threshold, including its sufficient direction.

- [Standalone Solution.lean](Solution.lean) is at the root of this folder. It imports only Mathlib and includes the complete negative proof. Its SHA-256 is `0693a07278241ba0ded102c09444d55fffdb466486445098984d1180808ff4c0`.
- [Modular proof](lean/Solution.lean) and all authored Lean dependencies are available under `lean/`.
- [Local validation](lean/VALIDATION.md) and [Lean axiom output](lean/AXIOMS.txt) record the previous revision's compilation and kernel replay on Lean 4.36.0. The revised standalone file is checked on Lean 4.35.0 by the [compatibility workflow](https://github.com/wildfew/pc5156-floquet/actions/workflows/pc005156-lean435.yml).
- [Checker record](check_output.txt) distinguishes the original official input precheck, the input precheck for this folder, and the local proof result.
- [Redacted Codex trajectory](trace/README.md) · [Tool activity](trace/tool-activity.jsonl) · [Research log](../log.md)

## Verify against the authorized task definitions

The public single-file proof uses independently written definitions of the model. The model equivalence to the original task definitions is checked locally. Compilation requires a Mathlib build compatible with the selected Lean toolchain. For a single-file proof that uses the original definition bodies, run the following command with Python 3.10 or later and an authorized copy of `Challenge.lean` from [the original task revision](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/d27b2359ba5cd1c8291485ee6e480ddabbf9a15a/tasks/PC-005156).

```sh
python scripts/build-standalone.py --challenge /path/to/Challenge.lean --output ../local-pc005156/Solution.lean
```

The output SHA-256 is `0621103a854ec26f39bcf6df9c288302c79ef051c8e5602692912c282fadad46`. The previous standalone revision (`50c8063077d54546951d52c6a07cb2ec427d28224bc99fcfcf57afa0c37c9367`) was compiled and kernel-replayed locally in Lean 4.36.0. The generated file includes the official definition bodies and belongs in the authorized review environment. Reviewers can also use the [bundled modular checker](lean/README.md) with a prebuilt local Lean 4.36.0 and Mathlib installation.

## Registered checker scope

The current V1 comparator reads `submission/Solution.lean` and expects the **affirmative** declaration `sublinear_frequency_quasi_local_logarithm`. The standalone file at that path proves the **negative** declaration `no_uniform_sublinear_threshold_qubits_two_body`. Registration of a separate negative target remains pending maintainer confirmation.

[Physics Commons submission #263](https://github.com/OpenRSI-Foundation/physics-commons/issues/263)
