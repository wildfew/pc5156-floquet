"""Build a comparator fixture from the public standalone submission."""

import argparse
import hashlib
import json
from pathlib import Path
import re


DEFINITION_IMPORTS = (
    "Mathlib.Analysis.CStarAlgebra.Matrix",
    "Mathlib.Analysis.Normed.Algebra.Exponential",
    "Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic",
    "Mathlib.Analysis.Complex.Exponential",
)
DEFINITION_SHA256 = "a9496497efb1dfe0b8c9a800cc32c9a089cd2341fbe21bd6c431db78d8b74c90"
TARGET = "sublinear_frequency_obstruction"
TARGET_STATEMENT = "∃ d k : ℕ, 0 < d ∧ ¬ PC005156.UniformSublinearThreshold d k"
IMPORT_PATTERN = re.compile(r"^import (Mathlib\.\S+)[ \t]*$", re.MULTILINE)
DEFINITION_BLOCK = re.compile(
    r"^section\n\n(?P<body>open Filter MeasureTheory\n.*?^end PC005156)\n\nend$",
    re.MULTILINE | re.DOTALL,
)
FORBIDDEN = (
    r"\bdebug\.skipKernelTC\b",
    r"\bLean\.Elab\.Command\b|\belab_rules\b|\bmacro_rules\b|@\[\s*command_elab",
    r"\bimport\s+Challenge\b",
    r"@\[\s*(implemented_by|extern)\b",
)


def prepare(submission: Path, project: Path) -> None:
    submitted_bytes = submission.read_bytes()
    if len(submitted_bytes) > 2_000_000:
        raise ValueError("Standalone submission exceeds the verifier's 2 MB limit.")
    source = submitted_bytes.decode("utf-8").replace("\r\n", "\n")
    code = re.sub(r"/-.*?-/|--[^\n]*", " ", source, flags=re.DOTALL)
    if any(re.search(pattern, code) for pattern in FORBIDDEN):
        raise ValueError("Standalone submission contains a verifier-forbidden construct.")
    if re.search(rf"^theorem {TARGET}\b", code, re.MULTILINE) is None:
        raise ValueError(f"Standalone submission is missing theorem {TARGET}.")
    definition_block = DEFINITION_BLOCK.search(source)
    if definition_block is None:
        raise ValueError("Cannot find the reviewed definition block in the standalone submission.")
    body = definition_block["body"]
    if hashlib.sha256(body.encode()).hexdigest() != DEFINITION_SHA256:
        raise ValueError("Standalone submission definition block differs from the reviewed digest.")
    solution_imports = tuple(dict.fromkeys(IMPORT_PATTERN.findall(source)))
    if not set(DEFINITION_IMPORTS).issubset(solution_imports):
        raise ValueError("Standalone submission is missing a required Mathlib import.")

    # The authorized namespace needs the same Mathlib notation and instances as the proof.
    challenge_imports = "\n".join(f"import {module}" for module in solution_imports)
    challenge = (
        f"{challenge_imports}\n\nsection\n\n{body}\n\nend\n\n"
        f"theorem {TARGET} :\n    {TARGET_STATEMENT} := by\n  sorry\n"
    )
    config = {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": [TARGET],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }
    project.mkdir()
    (project / "Solution.lean").write_bytes(submitted_bytes)
    (project / "Challenge.lean").write_text(challenge, encoding="utf-8", newline="\n")
    (project / "comparator.json").write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
    print("\n".join(solution_imports))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", type=Path)
    parser.add_argument("project", type=Path, help="path for the new fixture project")
    args = parser.parse_args()
    try:
        prepare(args.submission, args.project)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
