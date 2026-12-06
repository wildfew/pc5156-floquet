"""Build the registered negative proof from the original Challenge.lean."""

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
OFFICIAL_MODEL = re.compile(
    rb"\Aimport Mathlib\r?\n(?P<model>.*?^end PC005156\r?\n)", re.MULTILINE | re.DOTALL
)
REGISTERED_THEOREM = """theorem sublinear_frequency_obstruction :
    ∃ d k : ℕ, 0 < d ∧ ¬ PC005156.UniformSublinearThreshold d k :=
  ⟨2, 2, by decide, no_uniform_sublinear_threshold_qubits_two_body⟩

#print axioms sublinear_frequency_obstruction"""
IMPORT_LINE = re.compile(r"^(?:public )?import (\S+)[ \t]*$", re.MULTILINE)
MODULE_HEADER = re.compile(
    r"^(?:(?:public )?import [^\n]+|module|(?:@\[expose\] )?public section)[ \t]*\n",
    re.MULTILINE,
)


def challenge_definitions(challenge: Path) -> bytes:
    """Check the model revision and retain the source bytes through its namespace."""
    match = OFFICIAL_MODEL.match(challenge.read_bytes())
    if match is None:
        raise ValueError("Expected a PC-005156 Challenge.lean starting with its model.")
    model = match["model"]
    normalized = model.replace(b"\r\n", b"\n").strip()
    if hashlib.sha256(normalized).hexdigest() != DEFINITION_SHA256:
        raise ValueError("Challenge definitions differ from the locally checked revision.")
    return model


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
    model = challenge_definitions(challenge)
    imports = dict.fromkeys(DEFINITION_IMPORTS)
    blocks = []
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
    blocks.append(REGISTERED_THEOREM)
    header = "\n".join(f"import {dependency}" for dependency in imports)
    # Use the challenge's line endings for the generated text and keep the model bytes untouched.
    newline = b"\r\n" if b"\r\n" in model else b"\n"
    opening = (header + "\n\nsection\n").encode().replace(b"\n", newline)
    proof = ("\nend\n\n" + "\n\n".join(blocks) + "\n").encode().replace(b"\n", newline)
    return opening + model + proof


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--challenge", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument(
        "--lean-dir", type=Path,
        default=Path(__file__).resolve().parents[1] / "lean-435-ci-publish" / "lean",
    )
    args = parser.parse_args()
    if args.challenge.resolve() == args.output.resolve():
        parser.error("The output must be separate from the official challenge file.")
    try:
        result = build(args.challenge, args.lean_dir)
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
