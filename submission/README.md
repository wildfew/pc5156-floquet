# PC-005156 submission packet

Qiwei Zhang

## Result

The complete Lean proof establishes `¬ PC005156.UniformSublinearThreshold 2 2`. Two-level sites and a body bound of two suffice to refute the universal sublinear threshold in the official definitions. The [paper](../paper.md) gives the analytical result and the sharp worst-case threshold, including the sufficient direction.

- [Solution.lean](../lean/Solution.lean) is the entry point for the complete modular proof.
- [Reproduction](../lean/README.md) uses an authorized local copy of the official definition file. [Validation](../lean/VALIDATION.md) and the [Lean output](../lean/AXIOMS.txt) record the successful Lean 4.36.0 compilation and kernel replay.
- [Official checker output](../check_output.txt) records the input precheck on the initial manuscript submission. The registered official target is affirmative. The negative proof still needs an official target and verdict.
- The [work log](../log.md#lean-formalization-and-submission) records the formalization, tools, and observed outcomes.

## Generate the single-file proof

Run from the repository root with Python 3.10 or newer. Use an authorized local `Challenge.lean` from [the original task revision](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/d27b2359ba5cd1c8291485ee6e480ddabbf9a15a/tasks/PC-005156).

```sh
python scripts/build-standalone.py --challenge /path/to/Challenge.lean --output ../local-pc005156/Solution.lean
```

The generated file includes the official definition bodies and belongs in the authorized review environment. Its SHA-256 is `50c8063077d54546951d52c6a07cb2ec427d28224bc99fcfcf57afa0c37c9367` for this source set. That matches the standalone proof compiled and kernel-replayed on Lean 4.36.0. The proposed negative target is `no_uniform_sublinear_threshold_qubits_two_body`.

[Physics Commons submission #263](https://github.com/OpenRSI-Foundation/physics-commons/issues/263)
