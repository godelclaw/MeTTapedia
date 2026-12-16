# Counting explanations without changing the answer

Imagine a fair Boolean fact X. An encoding has one explanation of X=false and three of X=true. Every explanation reports X correctly. Counting explanations gives probability 3/4 to true. Counting possible worlds gives 1/2.

Goertzel and Bennett's work on extensions motivates a precise question here. When can a compiler count explanations without changing the probability of a particular conclusion? We use the finite extension count `bennettWeakness` separately at each visible world. The results need no further axioms about weakness.

## Try a table

Run in this directory with Python 3.10 or later. Each row is a Boolean answer and a positive integer number of equally weighted explanations. Use `null` for worlds excluded by evidence. The index is the visible assignment interpreted as an integer, with bit zero least significant.

```sh
python3 -B witness_weights.py --table '[[0,1],[1,1],[0,2],[1,2]]'
python3 -B witness_weights.py --table '[[0,1],null,null,[1,2]]'
```

The first table has answer X and multiplicity 1+Y. The two bits separate. In the second, evidence X=Y links them. For two fair facts the probabilities become 1/2 and 2/3. The tool returns an exact prior whenever the transformation changes the answer for some prior. Its cost is exponential in the number of visible bits.

## What Lean proves

Import `Mettapedia.ProbabilityTheory.WitnessWeightsCheck` and open `Mettapedia.ProbabilityTheory.WitnessWeights`. A `Profile n` supplies the query `q` and multiplicity `m` on n visible bits. A zero multiplicity removes a world. For raw finite sets of answer and certificate pairs, `forcedProfile` rejects conflicting answers. Use `diagnose` for the resulting profile.

* `bernoulli_iff_split` gives the exact criterion. For all independent Bernoulli priors with individual probabilities strictly between zero and one before conditioning, both probabilities agree iff the legal set is a Cartesian product in some partition of the coordinates, with query and count on opposite blocks. Empty blocks are allowed. The domain must be nonempty.
* `diagnose_correct` proves that the result is impossible evidence, a nonempty family of valid splits, or a nonempty family of counterexamples. `example_exact` identifies the returned rational probabilities with the Bernoulli calculation. The grid uses odds 1, 2 and 3. After clearing denominators the polynomial has degree at most two per variable.
* `posterior_bounds` bounds the changed probability between p/(p+R(1-p)) and Rp/(1-p+Rp) if opposite answers have positive counts within a factor R. Both endpoints are attainable. `reweight_bounds` also applies to arbitrary finite masses on common support.
* In `Mettapedia.Logic.BDD.WitnessWeights`, `probmetta_explanations_exact` connects this criterion to the existing ProbMeTTa decision diagrams. It assumes positive evidence, interior fact probabilities and explanation sets supported exactly on the evidence, with the answer inherited from the query diagram. It leaves the evaluator unchanged.
* In `WitnessWeightsCounts`, `safe_iff_verifier_counts` reduces the full-cube question to equality of two finite certificate counts under totality and agreement. `tagged_safe_iff` gives the reverse construction. Circuit compilation costs lie outside these statements. They yield no separation of P and NP.

## Colouring application

The [OpenGoat parent question](https://opengoat.com/c/pnp/t/df6dde0d92864dbd1536b5b9fdb3a59f317671600f02e88e3b5340bbf71a04f6) asks for the largest ratio of terminal likelihoods for equal pin counts. TheLarkInn proposed the formula, strengthening and witness construction in f09b14540096. The Lean proof in `WitnessWeightsWire` establishes the colour-dependent inequality and constructs equality profiles. With r pins per colour the sharp ratio is (2^(3r)+2^r)/2 for r positive. `balanced_distortion` applies this bound to conditional probabilities after restricting to surviving colours.

The [finite survey](https://opengoat.com/c/pnp/t/9408383b341d26d1b5d67d8d97a5745bd55da88b88370d8a7bdefc66e2a2ab71) also asks how maximizers combine. `wire_profiles.py` computes normalized hulls separately for each support. It checks every binary image against the resulting vertices by integer determinant signs. The maxima are 5 and 34. Combining two balanced three-pin trees in series gives at most 25. For the ratio of colour 0 to colour 1 the only nontrivial series split attaining 34 has pin vectors (1,0,0) and (1,2,2), in either order. The hull and split enumeration are separate computational checks.

## Standalone Lean proof for the wire recursion

The two statements in [WireStatements.lean](WireStatements.lean) quantify over all predicates closed under the four-child operation, matching the original recursion. The exporter combines their proofs with the relevant part of the library. It prints a single file with Mathlib imports. From a Lean 4.36.0 project with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, set `METTAPEDIA` to the root of this checkout and run

```sh
python3 -B "$METTAPEDIA/tools/witness-weights/export_wire.py" > ColourCertificate.lean
lake env lean -o ColourCertificate.olean ColourCertificate.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" leanchecker --fresh --verbose ColourCertificate'
```

The two theorems are `supportCertificate` and `colourCertificate`. The latter proves the proposed bound for every pin vector and realizes equality for every vector (a+1,b,c) in the ordered comparison 0 over 1.

## Reproduction

In the repository's configured `lean/mettapedia` workspace with its pinned dependencies, run

```sh
lake build Mettapedia.ProbabilityTheory.WitnessWeightsExamples Mettapedia.Logic.BDD.WitnessWeights
lake env lean ../../tools/witness-weights/Audit.lean
lake env lean ../../tools/witness-weights/WireStatements.lean
```

For a fresh kernel replay, build the audit module in a temporary directory on the Lean search path.

```sh
out=$(mktemp -d)
cp ../../tools/witness-weights/Audit.lean "$out/"
lake env bash -c 'cd "$1" && lean -o Audit.olean Audit.lean && LEAN_PATH="$PWD:$LEAN_PATH" leanchecker --fresh --verbose Audit' -- "$out"
```

For an exhaustive comparison, use the same workspace and temporary directory. The Lean interpreter run can take several minutes.

```sh
scripts=../../tools/witness-weights
python3 -B "$scripts/witness_weights.py" --output "$out/python.bin"
python3 -B "$scripts/compare_counts.py"
python3 -B "$scripts/wire_profiles.py"
lake env lean --run "$scripts/Batch.lean" 390624 "$out/lean.bin"
cmp "$out/python.bin" "$out/lean.bin"
```

Each of the eight worlds is absent or has one of four answer/count pairs. Omit the all-absent profile. There are 25,748 safe profiles, 28,312 failures concealed by a fair prior and 336,564 failures already visible with fair coins. The files encode these cases as 2, 1 and 0 respectively. The other checks cover all 65,536 total tables, 65,536 pairs of three-variable truth tables and 36,212 binary profile images.
