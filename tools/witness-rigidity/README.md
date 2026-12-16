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

## Classification over the field of three elements

Assume a Boolean indicator, n = d + m, M = 2ᵐ. Use the actual number of satisfying strings, including all free variables. A **copy block** consists of one latent bit copied into a nonempty odd number of positions. Any of the copies can be complemented. Every remaining physical position is fixed independently to zero or one.

| Weight | Structure of the support |
| --- | --- |
| M | m independent copy blocks |
| 5M/4 | m + 2 copy blocks. The sum of either four or five of the latent bits is one modulo three |
| Strictly between M and 3M/2 | m + 2 copy blocks. The sum of k latent bits equals a modulo three. Either k = 4 and a is zero or one, or k ≥ 5 with any residue |

All latent bits outside the sum are free. The first row follows from `Indicator.minimum`. The two other rows are exact equivalences, including the converse degree bounds, in `Indicator.second_iff` and `Indicator.thin_iff`. The degree is necessarily d by `DegreeLE.tight`. To see why the five-bit option is needed, the ten weight-one or weight-four strings on five bits admit no independent bit flip. A four-bit check on the same number of latent bits always admits one.

The integer count in `slice_formula` is

    2ᵏ (3w − 4M) = 4M (−1)ᵏ c,   c = 2 if a + k ≡ 0 (mod 3), and −1 otherwise.

At the endpoint the reduction already fails. On five bits the six integers 4, 11, 14, 23, 24 and 30, read in binary, define a degree-three indicator. Looking at bits 0 and 2, the observation 0 and 1 has three extensions. Every column varies and no pair agrees up to complementation. Even an arbitrary relation on four latent bits cannot cover these strings by pins and copies. See `Boundary.obstruction`.

### Why one check suffices

For the parity-twisted table F, call an affine form L centered if the sum of FL in each cell is zero. Call it active if it is nonzero somewhere on the support. Define B(L,H) by summing FLH in each cell. The key is `Pivot.rank_one`, which applies to arbitrary ternary tables before imposing Boolean values.

* For active L, the diagonal B(L,L) is nonzero. Otherwise each cell has at least one zero of L on its support, since every nonzero square is one. Then FL has at most e hits, contradicting its lower bound M/2.
* Any nonzero B has at least M/4 hits by its order. Two nonzero pairings must be simultaneously nonzero on some double. Otherwise their combined support count, with multiplicity, is at most e. A singleton pays nothing and a cell of size at least three pays at most two.
* Apply this to two active diagonals to see that B(L,H) is nonzero. The two masses in a double are equal and the centered values are opposite. If L + H and L − H were also active, B(L,H) and B(L + H,L − H) would share a double. That would give two nonzero ternary values neither equal nor opposite. Hence all active forms coincide up to sign on the support.
* Subtract each bit's affine prediction. Any active bit now separates every cell, so each cell has size one or two. All active predictors take value two on the same doubles. Comparing slopes on edges and squares aligns them up to complementation. The bits then read constants, literals, or two auxiliary bits u and v satisfying g(y) + u + v = 0 for one affine form g of the observed bits y.
* For Boolean indicators, comparing the parity signs of both extensions on a double and across singleton edges forces every active block to have odd size. Complementing the negative coefficients turns the affine check into a sum. For the converse, odd blocks preserve parity up to a global sign. Push the signed table through the copy map using `Vanishes.transfer`.

## Exact weights at fixed rank

Keep n and the row rank r fixed, and vary the system and target. Let M = 2^max(n − 2r, 0). For positive rank the first three distinct **positive** numbers of solutions are

| Level | Weight | Existence |
| --- | --- | --- |
| First | M | r ≤ n |
| Second | S = ⌈5M/4⌉ | r < n |
| Third | max(S + 1, ⌈21M/16⌉) | r + 2 ≤ n |

At rank zero the only positive weight is 2ⁿ. See `first_two_weights`, `third_weight`, `RankWeight.nontrivial`, `RankWeight.third_possible` and `RankWeight.no_rows`. Here `RankWeight` requires `LinearIndependent` rows. All the extrema refer to arbitrary systems on the Boolean cube, without additional constraints on where rows originate.

**Constructions.** A zero sum on a pair fixes both bits. For n ≥ 2r, put zero-pairs on r − 1 rows. Use one more pair for the minimum. When n − 2r is at least two, use a four-bit zero sum on the last row for S, leaving all other bits free. With at least four spare bits, a six-bit sum of one attains the third level. With fewer spare bits the unscaled counts are as follows.

| n − 2r | Second | Third, when available |
| --- | --- | --- |
| ≤ 0 | 2 by a two-bit sum of one | 3 by a three-bit sum of one |
| 1 | 3 by a three-bit sum of one | 4 by pinning a single bit and leaving two free |
| 2 | 5 by a four-bit zero sum | 6 by a four-bit sum of two |
| 3 | 10 by a four-bit zero sum and one free bit | 11 by a five-bit zero sum |

Use single pins and zero-pairs for any remaining positions that must be fixed. To see the upper limit on the number of levels at small nullity, take a bit separating two solutions. Its row is independent of the existing rows, so conditioning on it gives two systems of rank r + 1. Induction gives at most 2^(n − r) solutions (`system_capacity`).

**All intermediate weights.** For n = 2r + m and r positive, a weight strictly between M and 3M/2 is attainable exactly when it is a single k-bit residue count multiplied by 2^(m + 2 − k), for some 4 ≤ k ≤ m + 2. Necessity follows from the classification. The zero-pair construction gives sufficiency. See `RankWeight.thin_iff`.

**Optimal compilation.** For an arbitrary ternary Boolean indicator of degree d, if M = 2^(n − d) ≤ w < 3M/2, then the smallest number of ternary affine equations on the original bits defining its support is exactly ⌈d/2⌉. A full row rank system of that size exists (`Indicator.affine_system_iff`, `Indicator.optimal_rank`). Each equation costs at most two degrees, giving the lower bound. Conversely, after orienting copies, the equation x + y + t = 0 on Boolean bits forces x = y = t. This checks two extra copies per row, or pins two bits by setting t = 0. Check the latent sum on one representative per block. In particular every second-weight form for d = 2r is realizable by a rank r system (`Indicator.system_second_iff` and `Indicator.optimal_rank`).

## Independent finite checks

Run `python3 -B check_small.py` and `python3 -B check_systems.py` in this directory with Python 3.10 or later. No third-party libraries are used.

* On up to six bits, an exact multilinear coefficient transform and a separate generator of block partitions, residues and flips give identical sets of 4,704 indicators in the open interval. At second weight 3,696 use four checked bits and 304 use five.
* For affine systems, normalize a column basis to the identity, orient each other nonzero column by complementing its bit, and enumerate remaining column multisets and all targets. The ranks are 1 to 3, the respective upper bit counts are 10, 12 and 10, and the lower counts are 2r + 2. Unused bits factor out. These are 2,037,495 normalized cases including infeasible targets and possible equivalent systems. Of 36,084 in the open interval, 15,183 have second weight, split 10,206 and 4,977. The recognizer recovers the check directly from the solution columns and verifies its full support.
* `python3 -B check_ranks.py` includes zero columns and every rank through seven bits. The 3,279,863 normalized cases recover the first three levels when present, the upper limit, and the complete open-interval spectrum.

## Context and attribution

The [OpenGoat discussion](https://opengoat.com/c/pnp/t/9a5971858b47f4558769e230b393d9ccf8690e74ff6a7dbebad19242c20e3cc4) includes anItalianGeek's ternary argument and TheLarkInn's arbitrary-field first-moment residual. The [certificate statement](https://opengoat.com/c/pnp/t/96314042c9e2aab61a32c6fe84261a1b03228a0f87b6e612ff97993d0d3156a9) concerns the first gap. OpenGoat verified a separate proof by hansontang. The local development gives an independent Lean implementation and extends the argument with the second-moment analysis above. For background on the minimum see [Bishnoi, Clark, Potukuchi and Schmitt](https://arxiv.org/abs/1508.06020). No priority claim is intended.

## Reproduction

In the configured `lean/mettapedia` workspace run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.Spectrum Mettapedia.Combinatorics.WitnessRigidity.Boundary Mettapedia.Combinatorics.WitnessRigidity.ThirdWeight
lake env lean ../../tools/witness-rigidity/GapStatement.lean
lake env lean ../../tools/witness-rigidity/SpectrumAudit.lean
lake env lean ../../tools/witness-rigidity/ClassificationAudit.lean
lake env lean ../../tools/witness-rigidity/RankAudit.lean
```

For a clean output directory with prebuilt dependencies, run the following Bash commands in the same workspace.

```sh
set -e
out=$(mktemp -d)
lib=Mettapedia/Combinatorics/WitnessRigidity
mkdir -p "$out/$lib"
cp lean-toolchain ../../tools/witness-rigidity/{Classification,Rank}Audit.lean "$out/"
lake env bash -e -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  for m in Marginals Residual Degree Ternary Covariance Stability Spectrum \
           Affine RankOne Fibres Layout Presentation Factors Parity Inverse \
           Residues Transport CopyMap Encoded SliceCount Recode Labels SecondWeight \
           Thin Boundary Equations Decoder Compile RowRank Blocks RankSpectrum \
           Capacity ThirdWeight
  do
    lean -o "$1/$2/$m.olean" "$2/$m.lean"
  done
  cd "$1"
  for a in ClassificationAudit RankAudit
  do
    lean -o "$a.olean" "$a.lean"
    leanchecker --fresh --verbose "$a"
  done
' -- "$out" "$lib"
```

For the first gap alone, `export_gap.py` combines the checked sources and the three-part statement in a single file with Mathlib imports. In a Lean 4.36.0 project with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, set METTAPEDIA to this repository's root and run

```sh
python3 -B "$METTAPEDIA/tools/witness-rigidity/export_gap.py" > SupportGap.lean
lake env lean -o SupportGap.olean SupportGap.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" leanchecker --fresh --verbose SupportGap'
```

The exported theorem is `OG.S5014c065806e391d13603408ef3a5130`. The axiom audits for both versions use only propositional extensionality, classical choice and quotient soundness.
