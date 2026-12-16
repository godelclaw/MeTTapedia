# Witness sets near minimum support

Fix a nonzero polynomial function on the Boolean cube, with multilinear degree at most d over any field. Let w count the inputs where it is nonzero. Its weight relative to the minimum is ρ = 2ᵈw / 2ⁿ. For an indicator, w counts satisfying assignments.

**The first two gaps.** Either ρ = 1, ρ = 5/4, or ρ ≥ 21/16. Both thresholds are sharp even for a single equation modulo three. On four bits the equation with sum zero has five solutions. On six bits the equation with sum one has 21 solutions. Both equations have indicator degree at most two.

## How to read the proof

Import `Mettapedia.Combinatorics.WitnessRigidity.Spectrum`. In that namespace's parent, `DegreeLE.second_gap` gives the field-independent statement and `system_second_gap` specializes it to affine systems over the ternary field. `second_attained` and `third_attained` check the two examples. All comparisons of weights are in the natural numbers.

The key question about a partial assignment is how many ways it extends. Multiply the original table by parity. Project this signed table onto a smallest set of coordinates where its sum over some cell survives. On these m coordinates every cell has alternating nonzero mass, so each has at least one extension. Write M = 2ᵐ and e = w − M. If the order m exceeds n − d, the original ratio is already at least two.

1. The signed average of any bit given the m observations is affine. Subtract this prediction from the bit and multiply by the signed table. This residual vanishes on all singletons. Its weight is at most 2e, since k ≤ 2(k − 1) for k ≥ 2. A nonzero residual has weight at least M/2 by the same projection bound. This proves the first gap.
2. Below 21M/16 the first gap applied to the residual forces its weight to be exactly M/2. It sees a double, since concentrating only on cells of size at least three would give weight at most 3e/2. Test the residual against its own bit and project. The resulting covariance is nonzero on that double and has order at least m − 2. Each of its at least M/4 nonzero entries needs two residual hits. This uses all the hits. On such a cell the prediction is neither zero nor one, so the two hits exhaust the cell.
3. Two nonzero residuals must overlap on a double or their combined excess would be at least M/2. Their mixed covariance again requires M/4 cells. Thus they see exactly the same doubles. Every nonsingleton has some varying bit, giving exactly M/4 doubles overall. The proof uses neither positivity of signed averages nor division by two.

For r independent ternary equations, multiply the factors 1 − L² for their affine residuals L. This gives degree at most 2r, with arbitrary sharing, coefficients and offsets. For dependent rows use a basis of a consistent system to obtain the rank bound. Graph realizability is a separate condition.

## Context and attribution

The [OpenGoat discussion](https://opengoat.com/c/pnp/t/9a5971858b47f4558769e230b393d9ccf8690e74ff6a7dbebad19242c20e3cc4) includes anItalianGeek's ternary argument and TheLarkInn's arbitrary-field first-moment residual. The [certificate statement](https://opengoat.com/c/pnp/t/96314042c9e2aab61a32c6fe84261a1b03228a0f87b6e612ff97993d0d3156a9) concerns the first gap. OpenGoat verified a separate proof by hansontang. The local development gives an independent Lean implementation and extends the argument with the second-moment analysis above. For background on the minimum see [Bishnoi, Clark, Potukuchi and Schmitt](https://arxiv.org/abs/1508.06020). No priority claim is intended.

## Reproduction

In the configured `lean/mettapedia` workspace run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.Spectrum
lake env lean ../../tools/witness-rigidity/GapStatement.lean
lake env lean ../../tools/witness-rigidity/SpectrumAudit.lean
```

For a clean output directory with prebuilt dependencies, run the following Bash commands in the same workspace.

```sh
set -e
out=$(mktemp -d)
lib=Mettapedia/Combinatorics/WitnessRigidity
mkdir -p "$out/$lib"
cp lean-toolchain ../../tools/witness-rigidity/SpectrumAudit.lean "$out/"
lake env bash -e -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  for m in Marginals Residual Degree Ternary Covariance Stability Spectrum
  do
    lean -o "$1/$2/$m.olean" "$2/$m.lean"
  done
  cd "$1"
  lean -o SpectrumAudit.olean SpectrumAudit.lean
  leanchecker --fresh --verbose SpectrumAudit
' -- "$out" "$lib"
```

For the first gap alone, `export_gap.py` combines the checked sources and the three-part statement in a single file with Mathlib imports. In a Lean 4.36.0 project with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, set METTAPEDIA to this repository's root and run

```sh
python3 -B "$METTAPEDIA/tools/witness-rigidity/export_gap.py" > SupportGap.lean
lake env lean -o SupportGap.olean SupportGap.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" leanchecker --fresh --verbose SupportGap'
```

The exported theorem is `OG.S5014c065806e391d13603408ef3a5130`. The axiom audits for both versions use only propositional extensionality, classical choice and quotient soundness.
