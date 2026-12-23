# When one fewer observation reveals nothing

Let two populations use the same $k>0$ named readings. The readings may have different alphabets, even infinite ones. Assume **every deletion** leaves identical laws for the remaining $k-1$ readings. Write $\delta$ for total variation between the two laws of the complete record.

Three questions now have different answers.

| Experiment | Exact answer |
|---|---|
| An inspector receives one sample. Each possible transcript is determined by the readings it records and omits at least one reading. How much can the transcript law distinguish? | Zero, even after postprocessing |
| A subset of $r<k$ readings is announced. Can the populations be paired to match those readings? | Yes, with zero error |
| A single pairing must work for all inspections of at most $r$ readings. The inspector may choose its set after seeing the entire left sample. What is the smallest possible worst probability of seeing a mismatch? | $r\delta/k$ for $0\le r\le k$ |

For example, the uniform even and odd parity laws on eight bits give identical distributions for every disjoint adaptive transcript that leaves at least one bit unread. For a common pairing and seven inspections, the sharp error is $7/8$. The paired experiment compares two samples. A one-sided observer does not gain a distinguishing advantage of $7/8$.

## An exact test for arbitrary inspection rules

For each requirement $j$, let $M_j$ be any family of permitted inspection sets and let $b_j$ be its error budget. The following three conditions are equivalent.

1. One coupling meets every budget for every fixed inspection in the corresponding family.
2. One coupling meets every budget when an inspection set in $M_j$ can depend arbitrarily on the left sample.
3. There is a probability vector $u$ on the $k$ readings with

$$
\delta \sum_{i\in S}u_i\le b_j
\qquad (S\in M_j).
$$

Thus every family of costs on inspected sets can use the same comparison. This result makes no assertion about an inspector allowed to see both endpoints before choosing.

**Lower bound.** Under any pairing, unequal records have probability at least $\delta$. Assign each unequal pair to one coordinate where it differs. Normalize the resulting charges to obtain $u$. Inspecting a set catches at least the charge assigned to its members. For the cardinality bound, averaging over cyclic translates of any $r$ positions suffices.

**Upper bound.** Couple the common record mass first. Subtracting the same record mass from both sides preserves every deletion equality. For each $i$, pair the residual populations by their readings outside $i$. They must disagree at $i$, since the residual full records have disjoint support. All these plans have the same residual left law $\rho$, of mass $\delta$. Mix the plans with probabilities $u_i$. For *every* selection $Q(x)$ of an inspection set from the left sample,

$$
\Pr[\text{mismatch in }Q(X)] = \sum_x \rho(x)\sum_{i\in Q(x)}u_i.
$$

Choosing $u$ uniform proves the quota bound. For one-sided transcripts, each transcript event depends on a proper projection, possibly a different one for each transcript. Its two probabilities are equal. Disjoint transcript values can be postprocessed freely. Overlapping certificates require separate analysis.

## How small a family can witness failure?

For **perfect agreement**, testing every subset of at most $r$ readings suffices if the smaller population has fewer than $2^r$ positive-mass worlds. The catalogue itself may be infinite. The result is sharp. On $r+1$ bits, uniform opposite parity uses exactly $2^r$ worlds per side.

This size bound differs from the [bound for general error budgets](../couplings). To see the logarithm, pick a minimal conflicting family of $k$ readings. Finiteness of the two populations lets us start with one distinguishing reading for each cross pair whose complete readings differ. A minimal conflict has all deletion laws equal.

Choose a joint label $z$ with different masses. Classify each reading simply by whether it matches $z$ there. Write $D(S)$ for the signed mass of the event that the mismatches are exactly $S$. The deletion equalities give

$$
D(S)=(-1)^{|S|}D(\varnothing).
$$

Consequently after dropping any one position every remaining binary pattern occurs on both sides. Each side needs at least $2^{k-1}$ worlds. For binary readings the classification loses nothing. If $\beta$ is the signed mass of any one full label, then $2\delta=2^k|\beta|$. A parity event attains the full gap. If the two full laws also have disjoint support, they must be uniform on opposite parity classes.

## The v13 consequence

Keep D.31, full public observability and target rigidity on positive-mass public fibers. Fix a target with both phases defined. Complete neutral readings distinguish the two phases. Before choosing **any** coupling, there is a nonempty subcatalogue of $k$ neutral public bits with the following properties.

* The smaller phase has at least $2^{k-1}$ positive-mass worlds.
* A parity event on this subcatalogue has a strictly positive phase probability difference $\delta$. Every proper projection has identical phase laws.
* Every D.48 coupling disagrees on some primitive of that same subcatalogue with probability at least $\delta/k$. The primitive may depend on the coupling.
* Among couplings constrained only by the opposite marginals, the exact price for $r$ inspections is $r\delta/k$.

The proof uses positive mass directly, independently of any separate sampler support flag. The last upper bound need not meet additional buffer and gauge conditions. Only the complete neutral catalogue is guaranteed to separate the phases perfectly. A minimal discrepancy may have arbitrarily small positive advantage. The cardinality bound is logarithmic in support size, which can still be large in input parameters. There is no uniform efficiency claim for finding the subcatalogue or evaluating its primitives. The [full-record obstruction](../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13NeutralSyntaxCouplingObstruction.lean) remains in force.

## Proof map and background

[ObservationLaw modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use standard maximal coupling and finite marginal identities. Related background includes [Völlering on maximal agreement for processes](https://arxiv.org/abs/1608.01511) and [Ghorbani, Kamali, Khosrovshahi and Krotov on trades](https://arxiv.org/abs/1810.02296). In particular, the power-of-two minimum for unweighted binary trades is classical. Here the arguments treat arbitrary real weights, reduce arbitrary alphabets to binary tests, and connect the minimal discrepancy to the simultaneous inspection experiment. No historical priority claim is intended.

| Result | Lean declaration in `ObservationLaw` |
|---|---|
| Residual identity for every left-dependent selection | `allocate` |
| Fixed and adaptive inspection budgets | `menus`, `quota` |
| One-sided transcripts and independent pairings | `record_equal`, `individual` |
| Test size, sharpness | `small_core`, `perfect`, `Parity.sharp` |
| All alphabet sizes, then binary rigidity | `alternating`, `exact_gap`, `parity_test`, `parity_uniform` |

The [reading bridge](../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointReading.lean) and [exposure bridge](../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointExposure.lean) use the actual v13 ensemble and D.48 records. See `V13Joint.parity_obstruction` and `V13Joint.Core.price`.

From the Lean project directory after building the bridge and core targets, run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py ObservationLawAudit
lake env lean ../../tools/witness-rigidity/compatible/inspections/Bridge.lean
python3 -B ../../tools/witness-rigidity/compatible/inspections/checks.py
```

The independent checks cover 187 binary population pairs with equal deletion laws, 2,944 row identities for binary and ternary samples including nonuniform common mass, and 96 averages over fixed inspections for bijective matchings of three-bit parity.
