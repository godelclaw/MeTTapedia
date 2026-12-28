"""Run a cross-section of the independent, standard library checks."""

from pathlib import Path
import subprocess
import sys

BASE = Path(__file__).resolve().parents[1]
PROGRAMS = (
    "controls.py",
    "valuations.py",
    "reports.py",
    "peel_tables.py",
    "petersen.py",
    "rates/repeat.py",
    "rates/resolution.py",
    "rates/tropical.py",
    "decision/density/check.py",
    "decision/exact/check.py",
    "decision/order/check.py",
    "agreement/colouring/check.py",
    "agreement/colouring/six.py",
    "agreement/quantile/check.py",
    "agreement/partitions/check.py",
    "agreement/refinement/check.py",
    "agreement/threshold/atoms.py",
    "agreement/threshold/spectrum.py",
    "agreement/coupling/check.py",
    "agreement/coupling/neutral.py",
    "agreement/coupling/ordered.py",
    "agreement/coupling/resample.py",
    "agreement/coupling/support.py",
    "circuits/advice/check.py",
    "circuits/choice/check.py",
    "circuits/choice/faces.py",
    "circuits/coincident/check.py",
    "circuits/layers/check.py",
    "circuits/multilinear/check.py",
    "circuits/multiplicity/check.py",
    "circuits/queries/check.py",
    "circuits/restrict/check.py",
    "circuits/restrict/intervene.py",
    "circuits/restrict/threshold.py",
    "circuits/splice/blocks.py",
    "circuits/splice/check.py",
    "circuits/splice/masks.py",
    "circuits/splice/pins.py",
    "circuits/splice/readers.py",
    "circuits/splice/wirings.py",
    "circuits/transcripts/check.py",
    "four.py",
    "rounds/check.py",
    "rounds/balanced/check.py",
    "rounds/negations/check.py",
    "rounds/persistent/check.py",
    "networks/shared/bits.py",
    "networks/shared/common.py",
    "networks/shared/menus.py",
    "networks/shared/simultaneous.py",
    "networks/shared/budgets/protocols/comparison/check.py",
    "networks/shared/budgets/protocols/pullback/check.py",
    "networks/shared/budgets/protocols/pullback/private/check.py",
    "networks/shared/budgets/protocols/chain/check.py",
    "networks/shared/budgets/protocols/chain/graph/check.py",
    "permutations/frames/integer/check.py",
    "permutations/blocks/masks/unique/check.py",
    "permutations/edges/subset/check.py",
    "permutations/subsets/subsets.py",
    "cubics/five/check.py",
)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for number, name in enumerate(PROGRAMS, 1):
        print(f"[{number}/{len(PROGRAMS)}] {name}", flush=True)
        script = BASE / name
        subprocess.run(
            [sys.executable, "-B", script.name], cwd=script.parent, check=True
        )
    print(f"Passed {len(PROGRAMS)} programs")


if __name__ == "__main__":
    main()
