"""Build the checked single-file proof using a locally authorized Challenge.lean."""

import argparse
import hashlib
from pathlib import Path
import re


MODULES = (
    "NegativeTarget", "NegativeReduction", "SupportWitness", "SupportAlgebra",
    "PropagatorBridge", "TangentWord", "SingleSitePauli", "PauliChain",
    "Witness", "ObstructionBridge", "OnSitePhase", "PeriodicSchedule",
    "ConcreteFamily", "Solution",
)
DEFINITION_IMPORTS = (
    "Mathlib.Analysis.CStarAlgebra.Matrix",
    "Mathlib.Analysis.Normed.Algebra.Exponential",
    "Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic",
    "Mathlib.Analysis.Complex.Exponential",
)
DEFINITION_SHA256 = "a9496497efb1dfe0b8c9a800cc32c9a089cd2341fbe21bd6c431db78d8b74c90"
IMPORT_LINE = re.compile(r"^(?:public )?import (\S+)[ \t]*$", re.MULTILINE)
MODULE_HEADER = re.compile(
    r"^(?:(?:public )?import [^\n]+|module|(?:@\[expose\] )?public section)[ \t]*\n",
    re.MULTILINE,
)


def challenge_definitions(challenge: Path) -> str:
    """Keep the checked definition bodies and leave the admitted theorem behind."""
    source = challenge.read_text(encoding="utf-8")
    affirmative = re.search(
        r"^theorem sublinear_frequency_quasi_local_logarithm\b", source, re.MULTILINE
    )
    if not source.startswith("import Mathlib\n") or affirmative is None:
        raise ValueError("Expected PC-005156's original V1 Challenge.lean.")
    definitions = source[len("import Mathlib"):affirmative.start()].strip()
    if hashlib.sha256(definitions.encode()).hexdigest() != DEFINITION_SHA256:
        raise ValueError("Challenge definitions differ from the locally checked revision.")
    return definitions


def inline_module(name: str, source: str) -> str:
    body = MODULE_HEADER.sub("", source).strip()
    if name == "ObstructionBridge":
        # Combined Mathlib imports can close the congruence goal immediately.
        separated = "    congr 1\n    exact Complex.conj_ofReal T"
        if body.count(separated) != 1:
            raise ValueError("The reviewed ObstructionBridge source has changed.")
        body = body.replace(separated, "    congr 1 <;> exact Complex.conj_ofReal T")
    if name == "ConcreteFamily":
        # Private lemma names that are distinct across modules share this file.
        body = re.sub(r"\bactsOn_zero\b", "qubit_actsOn_zero", body)
    return body


def build(challenge: Path, lean_dir: Path) -> bytes:
    imports = dict.fromkeys(DEFINITION_IMPORTS)
    blocks = [f"section\n\n{challenge_definitions(challenge)}\n\nend"]
    for name in MODULES:
        source = (lean_dir / f"{name}.lean").read_text(encoding="utf-8")
        for dependency in IMPORT_LINE.findall(source):
            if dependency.startswith("Mathlib."):
                imports[dependency] = None
            elif dependency not in ("ChallengeDefinitions", *MODULES):
                raise ValueError(f"Unexpected local import {dependency} in {name}.lean.")
        body = inline_module(name, source)
        # PeriodicSchedule already ends with the section terminator used in the
        # checked single-file layout.
        closing = "" if name == "PeriodicSchedule" else "\n\nend"
        blocks.append(f"section\n\n{body}{closing}")
    header = "\n".join(f"import {dependency}" for dependency in imports)
    # Preserve the line endings of the previously checked standalone file.
    return (header + "\n\n" + "\n\n".join(blocks) + "\n").replace("\n", "\r\n").encode()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--challenge", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.challenge.resolve() == args.output.resolve():
        parser.error("The output must be separate from the official challenge file.")
    lean_dir = Path(__file__).resolve().parents[1] / "lean"
    try:
        result = build(args.challenge, lean_dir)
        args.output.parent.mkdir(parents=True, exist_ok=True)
        if args.output.exists():
            if args.output.read_bytes() != result:
                raise ValueError("Output already exists with different contents.")
        else:
            with args.output.open("xb") as destination:
                destination.write(result)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")
    print(f"SHA-256 {hashlib.sha256(result).hexdigest()}")


if __name__ == "__main__":
    main()
