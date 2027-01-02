# Distinctions, witnesses and computational cost

[Subsequent results on witness selection](../isolation/results/README.md) include a solution of the one-percent rereading problem. The verification counts and OpenGoat evidence below describe the earlier 142-commit series. See the [combined verification report](../isolation/results/verification/README.md) for the later totals.

[Theorem map and literature](map) · [Research commits and build commands](commits.tsv) · [OpenGoat evidence](open) · [Formal sources](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity)

A computation finishes a prefix. It can discard some histories, but a later request will specify both an acceptable result and a budget. **What information must survive, and what will it cost to use it?**

There are three separate questions. Can the retained information still answer each request? Can one policy meet several guarantees at once? Which observations must that policy actually buy? These questions already have different answers with two available actions.

## A four-request example

Consider four requests $a,b,c,d$. For each ordered pair of distinct requests there is a unit charge. A policy which sees only the pair has to assign the charge to one endpoint. It may randomize. Before an observation is erased it could avoid the charge entirely. How large must the allowed losses $b_i$ be?

All charges internal to a subset $S$ must land inside it. In this example those necessary conditions suffice.

$$
\sum_{i\in S} b_i\ \ge\ |S|(|S|-1).
$$

There are eleven nontrivial inequalities. For instance, budgets $(0.9,0.9,6,6)$ pass every test except the one for the first pair. Every nontrivial subset can be made the unique failure. Even arbitrary fixed nonnegative price vectors cannot replace any of the eleven indicator directions in a finite complete menu.

Now suppose the four budgets are known to be in increasing order. The cheapest pair, the cheapest triple and the full set suffice. If the order could also be reversed, five tests suffice. Keeping only the comparisons common to both orders loses all ordering information and brings the count back to eleven. The distinction that saves work is a **correlation among possible histories**.

For $n\ge2$ the [exact costs](../decision/order) depend on what one query returns.

| Observation | Result |
|---|---|
| Pass or fail of a chosen price inequality | $2^n-n-1$ queries in the worst case, even with adaptation |
| Same replies, finite random coins, false rejection and acceptance bounded by $\alpha,\beta$ | Exact optimal worst-case expectation $(1-\alpha-\beta)(2^n-n-1)$ for nonnegative errors with sum at most one |
| A weakly sorted order already known | $n-1$ further price queries |
| One of $m$ labels for order regions, at most $k$ tests stored per label | $m2^k\ge(n!/2)2^{n-1}$, with equality attainable |
| Arbitrary affine signs, three possible replies per query | Depth $d$ requires $3^d\ge n!/2$ even on positive inputs |
| Exact numeric inner products | $n$ singleton reads reveal everything |

The randomized lower bound holds on every feasible input. The affine proof distinguishes $n!/2$ tight profiles obtained by permuting $1,1,4,6,\ldots,2(n-1)$. The label bound optimizes the combined charge $\log_2 m+k$ over labels determined by orders. It leaves the entire tradeoff at a prescribed $m$ open. Numeric reads still require subsequent computation. None of these counts is a lower bound against all algorithms on binary encodings of the budgets.

## The common mathematics

### A witness may change with the request

Let $S$ be a finite offered set, $R(w,x)$ mean that witness $w$ serves continuation $x$, and $p(w,x)$ be its price in a preorder. A retained subset $D$ represents $S$ exactly when

$$
\forall w\in S,\ \forall x,\quad R(w,x)\ \Longrightarrow\
\exists v\in D,\quad R(v,x)\ \land\ p(v,x)\le p(w,x).
$$

Take the budget equal to the old witness's own price to see necessity. Transitivity gives sufficiency at every threshold. A witness is **private** in $D$ if some continuation accepts it and excludes all other equally cheap or cheaper members. An inclusion-minimal representative is exactly a representative with every member private.

Maximizing the minimum representative count over all offers inside a finite universe gives the largest private family. The adversary can offer that family itself. For a fixed offer the same shortcut would be wrong. With $n$ rows serving one request each and a universal row at the same price, the full offer needs just one row. The offer without the universal row needs $n$.

[Ordered prices](..) turn privacy into an induced matching at one level, a triangular pattern with identity diagonal blocks at $k$ levels, and an arbitrary triangular pattern with diagonal ones when the number of ordered prices is unrestricted. Peeling all rows with a private column simultaneously computes the least number of levels for a chosen family. A nonempty fixed remainder precludes any static ordering. Incomparable prices need the original preorder test.

### A history may change the question

Represent a budget test by the set of witnesses it accepts. On a finite universe **all** old compressions survive a change of observation exactly when each new test is a union of old tests. Pull back a future test to all predecessors that can enter it. This construction composes through branching histories. If a new test $B$ has a member $w$ lying in no old test contained in $B$, offer the complement of $B$ together with $w$. Deleting $w$ defeats the new observation while preserving every old one.

This [transport law](..) gives a concrete test for an [observer in the distinction calculus](../../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/Basic.lean). A common order-preserving change of cost is safe. A surcharge depending on the discarded history can reverse the preferred witness. In [GSLT paths](../../../../../lean/mettapedia/Mettapedia/GSLT/Dynamics/PricedPaths.lean), matching costs and outputs under forward simulation transports suffixes. A path already at its output and one still needing a step can have identical total costs and different remaining budgets.

For a concrete comparison, start with both paths and discard the completed one. The total report can still promise the output within one unit. With a single unit already spent and **no further spending allowed**, only the deleted path can answer. In [26,508 comparisons of nested menus](../valuations.py), 3,966 preserved total reports while changing split reports. The theorem `PricedPaths.split_iff` identifies precisely the stronger report with priced replacement.

[Goertzel's quantale treatment of weakness](../../../../../lean/mettapedia/Mettapedia/Algebra/QuantaleWeakness.lean) suggests pricing the possible extensions of a history. Here the extension worlds are pairs of continuations and thresholds. Bennett's weakness counts those worlds. For nested menus on a finite test space containing the attained thresholds, equality of counts detects exact preservation because the attainable worlds are nested too. Unrelated menus can have equal counts and disjoint worlds. The [quantale formulation](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessValuationPairs.lean) respects common multiplication on both sides. A join of incomparable rewards may match a target that no single witness reaches. This is precisely where a pooled score loses construction information.

### A policy must work for several requests at once

For finite histories $x$ and nonempty finite actions $a$, let $B_i(x,a)$ include the weight of the history for request $i$. Randomization is over entire policies $f$ with payoff $\sum_x B_i(x,f(x))$. For each nonnegative, finitely supported price vector $p$ set

$$
V_B(p)=\sum_x\max_a\sum_i p_i B_i(x,a).
$$

Every guarantee vector attainable in $B$ transfers to $C$ with losses $\varepsilon$ exactly when $V_B(p)-V_C(p)\le p\cdot\varepsilon$ for every such $p$. There may be infinitely many requests. The new policy may depend on the target vector.

* [Zero loss](../decision/exact). Under a stochastic observation, histories reaching the same state must have a common optimal action at each price. With $m$ actions, failure is witnessed by at most $m$ histories and $m$ priced requests simultaneously. Both limits are sharp. Make the conflicting sets into hyperedges. The least lossless memory is their chromatic number, even with randomization. Two requests and two actions already allow unbounded memory while each request alone keeps its full optimum.
* [Positive tolerances](../decision/density). For the hypergraph model each forgotten observation forces a charge $w_e$ onto some endpoint of group $e$. The loss at price $p$ is $\sum_e w_e\min_{i\in e} p_i$. Decomposing prices into layers proves sufficiency of all subset inequalities. The least uniform tolerance is the maximum internal weight per vertex. A fixed finite menu works for every nonnegative tolerance vector exactly when it includes the indicator direction of every connected nonsingleton induced subset. The four-request example uses the complete graph with both orientations.

The representative theorem allows a different replacement for each future test. The decision theorem keeps the correlations needed for a single policy. Treating the first guarantee as the second would interchange quantifiers.

## Three tests on actual mathematical objects

### The Petersen interval closes at 21

Take the [spoke cut](..) of the Petersen graph with three labelled colours. Both halves have 30 proper colourings. At most one, two, three, four and five price levels force respectively **12, 18, 20, 20 and 21** retained rows in the worst case. Additional levels leave the maximum at 21. The upper certificates reduce $2^{30}$ masks to $2^{27}$ tests by symmetry and a forced exposed column. Lean verifies the reduction, packed peeling calculations and lower witnesses.

The zero-one matrix has nonzero Smith factors $1$ repeated 24 times, then $5,5,10$. Rank is 26 in characteristic two, 24 in characteristic five and 27 otherwise. Reweighting the nonzeros over the four-element field gives rank **21**. A triangular minor forces that rank over every field for every choice of nonzero weights.

For $d$ independent copies, let $U_d$ denote the constant-price worst minimum and $P_d$ the maximum over fixed total orders with ties. Then

$$
\frac{21^d}{4d+1}\le U_d\le P_d=21^d .
$$

Tensor the rank factorization for the upper bound. Add the levels on the diagonal witnesses for the lower bound. Equal sums give an induced matching and there are at most $4d+1$ sums. More generally, [the common rate theorem](../rates) squeezes every **static totally ordered** price schedule between equal exponential rates. The schedule can change with length. A continuation allowed to select a preferred row by name can force every row even on universal support.

The number of rows needed is also a read cost. With a known menu, unknown active requests and monotone questions in batches $b_i$, [selection or an absence report](../rounds) is possible exactly when $\prod_i(1+b_i)$ exceeds the minimum cover size. On a worst Petersen offer two batches need six questions at one level, seven at two levels and eight at three or more.

### One order works for every field on Heawood

The [cut proof](../../cut-spectra) uses 19 balanced representatives, including 18 triangular minors of size 105. The exceptional representative changes rank with characteristic. With the point and line numbering in that proof, the order

`13, 5, 12, 6, 11, 4, 9, 8, 2, 10, 7, 3, 1, 0`

minimizes peak prefix rank in every field. The minimum is **96, 99, 102, 105** in characteristics two, three, five and all others respectively. The Grötzsch relation is zero at every cut by recolouring the original cycle using the shadows. The order and these lower bounds are Lean theorems. The full census over 80 Heawood cut representatives is also independently computed outside Lean.

### Which local distributions glue?

For the [partition theorem](../agreement/partitions), requests have specified answer distributions. Linked requests must lie in the same block of a specified partition. Agreement of block masses suffices for every such network exactly when a common order makes every block an interval. Hierarchies satisfy this condition. Requiring prescribed joint distributions changes the problem. Three fair bits cannot disagree on every pair. A deterministic tuple has at least one agreeing pair.

In [local three-colouring](../agreement/colouring), distributions on sets of at most six vertices need to agree on overlaps. Distances truncated at four suffice for graphs of girth at least nine. The level-six integer certificate uses denominator 209,537,280. The independent checker covers 3,567,830 labelled six-point matrices, 6,708 types and 1,351,328 six-to-five equations. Its 31,782 stored integers recover 496,371 counts across levels. At girth eight the same observation fails. This concerns local laws chosen from that observation and leaves the unrestricted minimum girth open.

## What changes in Goertzel's v13 programme?

The [catalogue](../agreement/coupling) separates the marginal, neutrality, buffer and gauge requirements. A common order gives a precise test for which demands can be checked separately and then sorted into one coupling. A positive conditioning window with an unsupported gauge can already invalidate direct sorting. Restoring hidden conditional laws after coupling the visible observations can preserve fairness in additional cases.

There is an exact result about D.48 in the concrete formal model. A prefix can read a gauge bit while reporting empty support. On a live paired event that bit is known, yet the original unsupported-gauge condition requires it to remain fair. Thus the original concrete scaffold admits no D.48 record.

For a **changed** support function charged by cardinality and empty on the blank prefix, such a record exists exactly when every raw gauge location read is charged. The least enlargement takes the union of reported support and raw gauge reads. It leaves legal prefixes unchanged, admits zero leakage and satisfies Definition 7.4 coherence in the modified model. The [D.31 and Definition 7.4 obstruction](../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13NeutralSyntaxCouplingObstruction.lean) is still checked. The [D.8 lock obstruction](../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointSupport.lean) survives every support choice. These results locate the precise change of assumptions and leave the original proof programme unresolved.

## What reaches unrestricted computation?

**The strongest unconditional growth bound here concerns restricted access.** For every sufficiently large even $n$ there is a simple bipartite graph of maximum degree 100 whose independent-set predicate needs at least $2^{\lfloor n/D\rfloor}$ [deterministic branching-program states](../circuits/splice), for a fixed explicit but very large $D$. Accepting runs may skip vertices, change order adaptively, merge histories and reread at most $\lfloor n/10000\rfloor$ times in total. The proof does not require termination on negative inputs. The [later proof](../isolation/percent/README.md) reaches $n/95$, including the $n/100$ target. The graph predicate has a linear-size circuit using an edge test per edge. A transition from this result to unrestricted circuit size would therefore be false.

**The closest transfer to general Boolean circuits concerns ambiguity.** The [common-input theorem](../circuits/multiplicity) permits arbitrary binary truth tables and shared gates. Given a sufficiently strong modular counting lower bound, a whole family of small complete verifiers for the complement must each admit many witnesses on the same input. The [map](map) gives the finite cost inequality. The quantitative list application uses an external tensor-network lower bound and counting translation. Their assumptions appear explicitly. The conclusion forces multiplicities and allows efficient verification.

A further separation arises in [Boolean interpolation](../circuits/multilinear). Agreement on Boolean inputs can hide repeated variables in a formal polynomial. The transfer identifies repetitions that must survive cancellation under a specified formal lower bound. An implementation can also benefit from [advice selecting a free input wire](../circuits/advice). Proving a lower bound for one encoding or one order cannot settle the cost of all such choices.

**P versus NP remains open.** The missing step is an unconditional cost bound on an explicit NP problem that survives arbitrary reuse, representation changes and the actual input access of the target model. A modular counting bound by itself still permits many witnesses. To turn the ambiguity result into a decision lower bound would require an independent argument controlling that ambiguity at a sufficient quantitative scale.

## Reproducing the results

Use the repository's [pinned Lean toolchain](../../../../../lean/mettapedia/lean-toolchain) and dependencies. From the repository root, the following commands check the index, build the selected targets, audit named results, rebuild the local sources in isolation and replay them together. The final command runs a selection of independent finite controls.

```sh
cd lean/mettapedia
W=../../tools/witness-rigidity
P=$W/compatible/priced
python3 -B "$P/guide/check.py" --history
lake build $(python3 -B "$P/audit.py" --targets)
lake env python3 -B "$P/audit.py"
lake env python3 -B "$P/guide/recheck.py"
python3 -B "$P/guide/controls.py"
```

The [register](commits.tsv) indexes 142 research commits, including 1,739 new project modules. The first 56 rows develop the representative theory and finite applications. Rows 57–62 cover products, 63–101 shared computation, 102–121 agreement, and 122–142 circuits and observation. Each row has a reading path relative to `tools/witness-rigidity`. [The index check](check.py) with `--history` requires the listed Git commits. Omit that option in a source archive. To print a focused build and replay, for example the final result on observation order, run `python3 -B "$P/guide/check.py" --row 142` in the same directory.

On Lean 4.36 the [combined replay](recheck.py) includes the later selection series. It checks 5,147 witness modules and 142 supporting project modules, for 5,289 in total. The input comprises 5,868 source files with 22,057 axiom requests, plus one generated import file. The counts below record the earlier series on Lean 4.34.

| Check | Coverage of the 142-commit series |
|---|---|
| [Combined named audit](../audit.py) | 10,331 distinct declarations across 275 imports, including 2,734 prior results, 7,457 additional core results and 140 interface results |
| [Witness module audit](../../../AllAxioms.lean) | 3,486 modules, 43,685 constant entries, 31,771 theorem entries |
| [Audit including local dependencies and both bridges](Coverage.lean) | 3,602 project modules, 57,736 constant entries, 38,464 theorem entries |
| [Isolated replay](recheck.py) | 3,953 source and audit files rebuilt with project artifacts removed from the search path, followed by `leanchecker --fresh` on the combined imports |
| [Finite controls](controls.py) | 60 Python programs, including adversarial observation, coupling, representation and access tests |

The two module counts overlap and include existing work. The replay at that revision verified 15,512 axiom reports, counting repeated checks in different audits. The declaration checks permit only `propext`, `Classical.choice` and `Quot.sound`. The two bridges import GSLT dynamics and v13. [Coverage.lean](Coverage.lean) uses the audit names assembled by the replay script. It runs inside that isolated project.

**Verification boundaries.** The [Petersen multiplicities](..), the [full cut censuses and Smith data beyond the spoke certificate](../../cut-spectra), [small unrestricted profile maxima](../profiles/gap), several [permutation counts](../permutations), finite pieces of [parity](../networks/shared/budgets/protocols/search/parity) and [fractional search](../networks/shared/budgets/protocols/search/fractional), and the [colouring tables](../agreement/colouring) rely on separate computations. Their articles give the exact division between formal reductions and independent checks, including the additional tools used for the larger enumerations. Formalizing those remaining computations would extend kernel coverage. No external circuit or polynomial lower bound is imported as an axiom.

**Public evidence.** The [OpenGoat ledger](open) distinguishes publication, reuse, scoped decisions and point credits. Its [machine-readable records](ledger.csv) can be checked against saved public event pages. The local Lean checks and OpenGoat judging have separate status.
