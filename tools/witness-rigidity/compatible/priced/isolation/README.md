# Selection of an isolating filter with restricted rereading

[Unified guide](results/README.md) · [Illustrated PDF](results/Selection.pdf) · [Proof and experiment index](results/milestones.tsv) · [Verification](results/verification/README.md) · [OpenGoat status](results/open/README.md)

Given a satisfiable Boolean formula on $N$ assignment bits, return any index in a fixed list of filters such that exactly one satisfying assignment belongs to the chosen filter. A filter may be an arbitrary subset of the Boolean cube, with no bound on description size. The list, the deterministic branching program and its terminal labels may be designed jointly. The same list must work for all satisfiable inputs at the specified dimensions.

[Every sufficiently large record length](triggers/README.md#every-sufficiently-large-record-length) admits a choice of logical dimensions forcing more than $2^{\lfloor B/(D(\lceil\log_2 B\rceil+2))\rfloor}$ states. The proof allows distinct signed layouts for different branches, copies, partiality and free parity observations.

See also [CNF filters and shared indices](cnf/README.md) for a limitation when all auxiliary coordinates are visible.

[Exact decompositions at fixed prices](layers/README.md) split integer and fractional demands into private families, preserving all weights and the price order.

[Two-cycle tests and potentials](duality/README.md) characterize when a change of costs or feasibility preserves every balanced transition. In the mixed-sign case agreement forces rigidity on cyclic edges.

[Unbounded error from keeping only cycle signs](pairing/README.md#unbounded-loss-from-keeping-only-the-signs-of-simple-cycles) gives an explicit lower bound on both rate ratios and an exact bipartiteness test for pair reports.

[Pairing coordinates](pairing/README.md) bounds the filter rate on all words from a two-letter cost test, allowing a different matching for each word.

[Two pentagons](orders/README.md#two-pentagons-separate-the-rates) have identical signs for all directed price entries and all simple cycle sums, yet different filter rates and different packing capacities.

[The exact cycle test](orders/README.md#the-exact-cycle-test) decides when contextual prices allow polynomially many filters. One nonpositive cycle forces exponential cost and loses at least one full unit of packing capacity.

[The cost of forgetting prices](orders/README.md) gives the sharp finite number of filters when local rankings are discarded, allowing different price ranges in every color and coordinate.

[Eight-cycle separation](anchors/README.md#an-exponential-gap-on-disjoint-eight-cycles) gives an exponential gap between the largest clique and the required number of shared filters, already at degree two.

[Shared answers and graph coloring](anchors/README.md) identify the exact filter cost of keeping a shared answer for every center. The largest clique is given by binary nullities of marked induced subgraphs.

[Compact three-literal grids](ports/README.md#explicit-compact-3-cnf) use $1120v+1$ variables and $4129v+1$ clauses for global read-once lower bounds and unrestricted residual counts.

[Eight bits per vertex](ports/README.md#eight-bits-per-vertex) give a witness relation with one local parity check per bit.

[Overlapping coordinate systems](ports/README.md) use the ordered representative bound to count centers exposed by tests with several answers.

[The cost at a state on actual inputs](binary/README.md#cost-at-a-state-on-actual-inputs) forces exponentially many different continuations at one physical selector state, keeping all copies consistent.

[Multiple observations and noninjective projections](binary/README.md#multiple-observations-and-noninjective-projections) trade the number of columns against ambiguity and the number of erased witness bits.

[One witness bit per directed edge](binary/README.md) bounds the total fraction of words that filters can isolate across all large conflict sets.

[Allowing a gap between the two decisions](gap/README.md) proves an exponential deterministic state bound even with a small linear allowance for conflicting edges.

[Adaptive observation masks](masks/README.md) characterizes when a change of observed coordinates preserves normalized products and applies the result to [reread bias](percent/README.md).

[One reread per ninety-five vertices](percent/README.md) proves the stronger branching-program bound for testing independent sets, including the one-percent case with arbitrary skipping. [Replication number](replication/README.md) strengthens this by allowing unlimited probes on each of the retested variables.

[Exact supremum for the two optima](walks/README.md#exact-supremum-for-the-two-optima) proves that $2^b$ is sharp and unattained for every $b>0$, even with one final lookup. A [six-bit example](walks/README.md#a-six-bit-instance) increases the optimum from nine to ten states.

[Approaching the full size ratio](walks/README.md#an-arbitrarily-close-approach) gives an explicit family reaching $(1-1/s)2^b$ for any positive integer accuracy parameter $s$.

[Nearly uniform sums after erasures](walks/README.md) develops pointwise estimates for address distributions.

[Addresses after erasures](addresses/README.md) gives simultaneous counting and completion guarantees for arbitrary sets of inspected positions.

[Two copies and one actual reread](addresses/README.md#two-copies-attain-the-exponential-factor) attain a constant fraction of the full $2^b$ size ratio for identifying $b$ pairs, on linearly many sites.

[Residual functions and the cost of sharing a state](residuals/README.md) characterizes free branching program size by the number of distinct questions remaining in an unrestricted program.

[Randomized answers and allowed errors](coalitions/README.md#randomized-answers-and-allowed-errors) reduce exactly to the maximum union of Hamming balls. A uniform translation equalizes success across inputs.

[Exact message cost](coalitions/README.md#the-exact-number-of-bits-for-all-minimum-arrays) is one bit per object for every budget from two on, simultaneously, with no free observations. A section with fixed public observations gives a general transfer theorem.

[One independent bit at every object](coalitions/README.md#a-full-independent-bit-at-every-object) realizes every one of the $2^n$ assignments to two-rival responses on $n=71\cdot4^r$ objects in a single labelled pair table.

[Independent choices behind one pair table](coalitions/README.md#independent-choices-behind-one-pair-table) give exponentially many private row profiles of optimal arrays with identical pair counts.

[Equal labelled pair counts](coalitions/README.md#when-all-labelled-pair-counts-still-miss-a-distinction) leave a difference at every object of two minimum 35-column arrays. The lesser residues force a common curve outside a bounded set.

[Observations surviving a coalition](coalitions/README.md) give the sharp partial coverage curve from the number of observations and the full cover number. Two budgets detect equality everywhere.

[Fixed and uniform limits](cap/README.md#fixed-and-uniform-limits-over-all-row-counts) show that the coefficient one is sharp at every sufficiently large row count, with an exact eventual inverse formula for each fixed cap of at least three.

[Exact extension costs](cap/README.md) identify when counting positive incidences alone determines the minimum number of additional tests.

[Sharp extension coefficient](anchor/README.md#the-sharp-uniform-extension-coefficient) gives $(1+o(1))\sqrt m$ additional tests, uniformly in the number of columns and the cap. A shortest column supplies both required incidence bounds.

[Two incidence moments](anchor/README.md#a-theorem-from-two-incidence-moments) give a sufficient condition for capped repairs when supports and ranks grow along missing directions.

[Cost of a local table](anchor/README.md#cost-of-a-local-table) quantifies the saving from using a single positive incidence on popular ranks.

[Shared digits for nested supports](anchor/README.md#assigning-the-shared-digits) separates different support sizes by a digit on which both supports must use the same translation.

[Balancing observations with shared coordinates](anchor/README.md) permits groups to share some of their choices and still enforces a cap on each test.

[A uniform extension bound](bands/README.md#a-uniform-coefficient-below-11) gives a coefficient of $1.0996085664\ldots$ on the square root of the number of original tests, with the cap enforced on every test.

[Grouping comparable supports](bands/README.md) localizes inclusions of bounded weight difference after deleting a controlled fraction of the columns.

[Distinct intersecting columns](upgrade/README.md) admit a full four-pattern extension with at most $4\lceil\sqrt m\rceil$ extra rows. The two optima have the same uniform asymptotic law.

[The uniform asymptotic law](scale/README.md#a-single-law-over-the-entire-range) gives the optimal row count and encoded DNF term count even when the intensity and cap oscillate.

[The exact crossover](scale/README.md#the-exact-crossover-for-four-patterns) attains the quadratic lower bound for all positive limiting intensities, including the golden ratio at intensity one.

[Uniform pair-cover asymptotics](scale/README.md) include all fixed, growing and oscillating caps in a single estimate.

[Capped binary arrays](assembly/README.md) combine line intersections and balanced point sets. Distinct slopes across groups allow the same rows to cover pairs and distinguish columns.

[Prescribed differences](design/README.md) realize finite patterns by controlling the number of translations that leave too few candidates for another vertex.

[Simultaneous balancing](plane/README.md#balancing-every-coordinate-at-once) selects any prescribed number of distinct tuples of line covers with a uniform bound on every coordinate load.

[Many small supports](plane/README.md) encode information while preserving intersection with every line of a fixed set of directions on a modular grid.

[Counting almost perfect matchings](nibble/README.md#counting-almost-perfect-matchings) derives an explicit counting bound from the survival tests for regular uniform multihypergraphs.

[The exact observation order](nibble/README.md#the-test-order-is-sharp) is $2k-2$ for arbitrary starting laws and $k\ge2$. One fewer vertex leaves a constant error on a singleton after one round.

[Small survival tests in the Rödl nibble](nibble/README.md) control every round using at most two links, with an explicit finite error for arbitrary intermediate laws.

[The quadratic lower bound](spread/README.md#a-quadratic-lower-bound-in-the-transition-region) forces a golden-ratio coefficient at unit intensity, for both binary tests and bounded-width rewrites.

[A joint bound on intersection and distinctness](spread/README.md#a-joint-obstruction-to-intersection-and-distinctness) charges both effects against the same incidence budget and transfers to arrays and rewrites.

[A finite spread lemma](spread/README.md) counts histories containing a witness and pairs histories to obtain disjoint witnesses from two different families.

[Row budgets](families/README.md#row-budgets-between-the-two-extremes) connect the width of a rewrite to the costs of separating and covering pairs.

[An exact minimum from the binary column bound](families/README.md#exact-rewrite-size-with-two-zero-sites) gives a family with 595 compulsory terms at width 37 and an eight-term optimum at width 70.

[The tradeoff between width and term count](families/README.md#how-extra-width-changes-the-guarantee) gives matching bounds up to constants on the fraction saved for every width allowance.

[A guaranteed saving at unchanged width](families/README.md#a-guaranteed-saving-at-unchanged-width) uses the ground-set deficit to control the cost of merging neighboring terms.

[Binary covering arrays](families/README.md#an-exact-translation-into-binary-covering-arrays) describe the minimum rewriting size of an explicit family at every width.

[Width constraints on new terms](families/README.md#small-supports-and-width-constraints-on-new-terms) force nearly the deletion bound on small supports. On 36 sites one extra unit of width cuts the exact minimum from 300 to 120.

[Allowing new DNF terms](families/README.md#allowing-arbitrary-new-terms) gives the sharp two-zero bound and a lower bound from clique-free hypergraphs.

[Counting short minimal transversals](families/README.md#counting-short-minimal-transversals) gives the exact maximum, equality cases, monotonicity of the Kraft sum and an overlap penalty.

[The exact cost of term deletion](families/README.md#exact-cost-in-distinct-variables-and-terms) counts both distinct variables and retained terms, with a consequence for nonconstant promises.

[Two families and monotone DNF](families/README.md) proves the skew and symmetric bounds, sharp term deletion, and the same guarantee for ordered prices.

[Transversal-critical hypergraphs](ground/README.md#critical-hypergraphs) gives their exact maximum order for fixed transversal number at least three and sufficiently large rank.

[Pricing the number of pairs](ground/README.md#pricing-the-number-of-pairs) optimizes ground-set size plus any nonnegative integer reward per pair.

[Construction and equality](ground/README.md#construction-equality-and-exact-losses) identifies every extremizer and accounts exactly for unused and repeated sites in the stability window.

[Exact upper bound and stability](ground/README.md#exact-upper-bound-and-stability) gives the optimal ground-set bound for fixed smaller side and sufficiently large larger side, including a linear stability window.

[Dominant region](ground/README.md#a-dominant-region) localizes almost all first entries to one set and bounds the number of missing subsets in that set.

[A linear remainder](ground/README.md#a-linear-remainder-for-the-ground-set) bounds the ground set when the smaller side of each intersecting pair has fixed size.

[Missing replacements](ground/README.md#missing-replacements-measure-a-deficit) bounds the number of failed one-site substitutions by the unused mass in the set-pair inequality.

[Ground sets of intersecting set pairs](ground/README.md) controls a specified part of a random order while excluding other fully observed sets.

[Raising coverage by one](persistent/README.md#raising-coverage-by-one) proves a sharp bound for arbitrary multiplicity and uses it to bound the cost of a fixed observation with one persistent error.

[Adaptive and fixed observations](persistent/README.md#adaptive-and-fixed-observations) bounds the sites accessible under persistent corruption, including sharp local counts after fixing positive sites.

[Distinct probes under persistent errors](persistent/README.md) applies the Bollobás inequality to the total cost of set pairs and gives a deterministic correction for missing intersections.

[The exact affine exception](peeling/README.md#the-exact-affine-exception) determines when the unique optimal affine completion is even parity and computes the exact two-word improvement over every face.

[Allowing arbitrary completions](peeling/README.md#allowing-arbitrary-completions) proves the same leading coefficient when both the reference and the map from free to dependent sites can be chosen optimally.

[Changing the reference](peeling/README.md#changing-the-reference) gives a two-condition test for full rank and computes the exact rank and count for thresholds at any reference.

[Sharp leading constant](peeling/README.md#sharp-leading-constant) gives matching lower and upper estimates for distance to equality in the full-rank count, the zero-hit score and arbitrary hereditary tests.

[When the two losses coincide](peeling/README.md#when-the-two-losses-coincide) characterizes equality by induced cubes and computes both losses and every nearest anchored cube for a complemented downset with the empty word added.

[Distance from equality](peeling/README.md#distance-from-equality) bounds the number of edits to reach a cube by an explicit multiple of the excess in the full-rank count. For hereditary trigger tests only the prohibited sites enter the multiplier.

[A vertex boundary estimate by interpolation](peeling/README.md#a-vertex-boundary-estimate-by-interpolation) proves a consequence of Harper's theorem by induction on the two slices, with equality at the complete Hamming balls.

[How many sets of questions can all be essential?](peeling/README.md) connects private representatives and full centered eluder rank. The number of full-rank sets equals the number of oracles exactly for a subcube. A decomposition by closed sets controls the excess.

[Distance to an optimal filter](rigidity/README.md#distance-to-an-optimal-filter) reduces stability to the individually prohibited coordinates. Below an explicit loss threshold, completing the missing fibers gives an optimal filter.

[How much does a deletion cost?](rigidity/README.md#how-much-does-a-deletion-cost) proves an exact additive range for each missed-label threshold and determines its unique runner-up on at least three sites for intermediate thresholds.

[Which coordinates and assignments are essential?](rigidity/README.md#which-coordinates-and-assignments-are-essential) classifies optimal filters for arbitrary target families. Complementing every singleton target changes the minimum from exponential to linear while preserving exactly which coordinates separate the targets.

[All ties for missed labels](rigidity/README.md#all-ties-for-missed-labels) gives the exact equality conditions for every increasing event. At each intermediate threshold the full filter wins uniquely, and the best proper filter falls short by one setting.

[Classification for arbitrary forbidden intersections](rigidity/README.md#classification-for-arbitrary-forbidden-intersections) determines every maximum ternary family. One sign per connected component of minimal patterns suffices, even with no product structure and an empty-reverse condition.

[A sharp loss from inconsistent signs](rigidity/README.md) quantifies the deficit of two decreasing tests from their common pivotal supports, with a matching example for every overlap.

[Exponential ambiguity](triggers/README.md#exponentially-many-survivors) allows up to $2^{(1-\delta)N}$ satisfying assignments for any fixed $\delta>0$ on suitable layouts. The lower bound even allows a separate cap per block, with an exact covering criterion for the common witness.

[Arbitrary terminal filters](triggers/README.md#arbitrary-terminal-outputs-on-ordinary-formulas) still require exponential states on satisfiable formulas with a linear number of prefix symbols. This allows different filter lists in each branch, free parity observations and unlimited retests at a bounded number of physical sites.

[Free physical parity information](triggers/README.md#certifying-a-terminal-by-extra-zero-observations) still forces exponential state cost for ordinary formulas with a common polynomial pool. The general transfer permits a short certificate depending on the input and the returned index.

[Exact directed intersections](triggers/README.md#exact-directed-intersections) give an injection with a witness for every surviving subpattern and sharp counts for arbitrary forbidden intersections.

[Singleton intersections](triggers/README.md) control which edge tests can be lost to each of many arbitrary filters using one common choice of assignment and mask.

[Retesting with free parity observations](corners/README.md#retesting-with-free-parity-observations) retains the exponential state bound with linearly many parity checks, even with separate equations per program and unrestricted rejecting runs.

[Local extensions](corners/README.md) reduce the exchange condition in the replication bound to triples of selected histories. [Overlapping parity promises](advice/README.md#many-independent-choices-of-the-promise) retain exponential cost on the conflict gap even when separate programs can behave arbitrarily outside their own cells.

[Verifying advice](advice/README.md#verifying-advice-during-a-free-computation) charges a second predicate by the number of distinct constraints remaining at each cut in a free computation.

[Randomization and advice](advice/README.md) gives a single hard input distribution for all small sound graph programs and bounds the information needed to choose a successful one. It also gives [a law on uniquely satisfiable formulas](advice/README.md#isolation-on-a-visible-distribution-of-formulas) simultaneous over arbitrary lotteries on reliable components with different filter lists.

[The exact price of an adaptive transcript](observations/README.md#the-exact-price-of-an-adaptive-transcript) connects the centered eluder dimension to priced representatives and variable-length codes.

[The exact fixed-gap exponent](majority/README.md#the-exact-fixed-gap-exponent) for depth-three promise majority yields [a superquadratic witness requirement](banks/README.md#lower-bounds-with-a-fixed-filter-list) for signed subcube predicates. [Three labels and the cost of ambiguity](alphabet/README.md) determines the exact minimum when witness predicates are arbitrary.

[Positive width in signed DNFs](majority/README.md) bounds failure on independent completions by a product over distinct live terms.

[Many possible answers at zero](banks/README.md) gives logarithmic witness length and a constant probe bound with a fixed list valid on every nonempty assignment set.

[A bounded-error separation](sampling/README.md) gives a fixed valid list with 300 nonadaptive probes at error at most one third on a family where every exact selector requires linearly many probes.

[Adaptive witness queries](observations/README.md#adaptive-witness-queries-and-a-one-bit-saving) can share certificates across paths, saving one bit when priced by the rank of the distinctions they reveal. The results include an advice bound.

[Which observations matter](observations/README.md) bounds the number of tests that distinguish legal successes from forbidden inputs. It discounts duplicate and complementary responses and handles overlapping certificates.

[Priced groups](blocks/README.md) gives an exact criterion for forcing isolation to disclose every budget test. The criterion allows arbitrary restrictions on the witnesses that can share a point.

[Directed certificates](blocks/README.md#exact-threshold-in-physical-prefix-formulas) sharpen the fixed-list guarantee to $50vK<2^N$ at an explicit prefix capacity. The threshold is exact in terms of the number of minimal violations for forcing decoding with directed supports.

[Selective families](selective/README.md) extend the guarantee past the arbitrary-list threshold by counting large filters and compressing batches of test assignments.

[Bounded valid lists](selective/README.md#a-sharp-leading-constant-for-bounded-valid-lists) have minimum length $(3+o(1))q^4$ when there are $q^5$ assignments, the filter size cap is $q$, and the prefix length satisfies the stated bounds. These lists also give an [obstruction to formula encodings](shared/README.md#several-cuts-tolerate-a-linear-number-of-conflicts) with arbitrary numbers of solutions and a linear allowance for conflicts.

[Shared witness tests](shared/README.md) give additive information bounds across a common family of input cuts, including ambiguous isolation without a common witness.

[Recombining independent sets](hybrids/README.md) bounds covers with a different variable partition for each certificate, even when each assembly can violate up to $7v/40$ edges. [Correlating the pieces](coupling/README.md#three-eighths-of-the-vertices-in-conflicting-edges) raises the allowance to $3v/8$ for smaller pieces and gives exponential lower bounds for decomposable circuits with arbitrary sharing.

[The price of separate observations](coupling/README.md#how-much-reuse-pays-for-separate-observations) proves that the number of times a supplier must be reusable is exactly the maximum size of an antichain of allowed requests below its value, in the worst case over samples.

[Independent products](coupling/README.md#the-exact-price-of-a-change-of-representation) multiply the exact price before rounding. A [degree-three ladder](coupling/README.md#a-symmetric-ladder-with-exponential-reuse) separates every principal test from simultaneous use. [Changing the price](service/README.md) characterizes the minimum number of new matches needed to lower it.

[Editing product filters](service/README.md#isolation-with-the-same-number-of-filters) localizes the first decrease in simultaneous assignment cost to a single line or two column changes. Sharing a base edit across every occurrence can save at most one edit under the success-preservation hypothesis.

[Adaptive choices of filters](choices/README.md) identify when a fixed option is already optimal for every capacity and give a 27-row system where no single adaptive policy minimizes every deficit. The [fractional relaxation](fractional/README.md) has a strict gap on a second menu, with a five-pool certificate.

## Theorem

There is an absolute integer $D>0$ with the following property. For every fixed natural number $d$ and all sufficiently large even $v$, put $t=\lceil\log_2(100v)\rceil$. For every witness dimension

$$
(8d+3)t \le N \le t^2
$$

there is a capacity for ordinary Boolean formulas with physical bit length $B\le6000vt^6$. For **every** fixed list of at most $B^d$ filters, every selector that retests at most $\lfloor v/95\rfloor$ distinct physical bit positions on each satisfiable input needs more than

$$
2^{\lfloor v/D\rfloor}
$$

states. [The replication proof](replication/README.md#isolation-selectors) permits arbitrarily many probes of each of those positions. The same $N=t^2$ works eventually for each polynomial bound on the list length. The smaller endpoint allows logarithmically many assignment bits if the exponent is fixed in advance.

Here $v$ counts varying bits in a hard family. In particular this is an exponential bound in $v$, with a polylogarithmic loss when expressed in terms of physical input length. Neither the exponent nor the reread allowance is claimed to be a constant fraction of $B$. The bound allows skipping, adaptive query order, cycles, merged histories, arbitrary preprocessing of the list and free relabeling of terminal states. Malformed and unsatisfiable inputs impose no obligations. A list without coverage cannot have such a selector.

A [two-stage label table](advice/README.md#a-shorter-witness-dimension) reduces the leading term of the sufficient witness dimension to $(d+1)t$ with an explicit additive margin and length $B\le24000vt^7$. For $d\ge2$ a [matching limit on the leading coefficient](coverage/README.md#leading-coefficient-for-decoding-incidence-tables) holds for exact decoding from incidence templates. The [exact minimax value](minimax/README.md) gives the smallest possible worst expected deletion loss when a labeling law must work before the column is known.

### Input representation

Use prefix notation for formulas built from variables, Boolean constants, NOT, AND and OR. A symbol consists of a header naming a variable or one of four operations, followed by one data bit. Only a constant uses the data bit. Every other data bit and all trailing padding are zero. Any fixed injective header code into $k+1$ bits works, where $k=\lceil\log_2 N\rceil$. All $N$ assignment coordinates count, including unused variables. The program can query individual bits at arbitrary positions.

Let $u=1+3t4^k$ and $r=1+100(u+1)$. The allocated number of symbols is

$$
(1+3N)+((1+v(r+1))+(1+v(r+4))+1)+1.
$$

Multiply by $k+2$ for the physical length. The bound counts repeated subtrees. There is no parity operation in the syntax. Balanced parity has two copies of each child and at most $3\cdot4^k-2$ symbols.

### Why the index carries a decision bit

Use an [independent-set host](../circuits/splice/README.md) on $v$ vertices. Give each edge a distinct $t$-bit label and write $T_i$ for the labels incident to vertex $i$. Orienting by the bipartition makes both endpoints use the same label. There are at most 100 labels in any row.

The list $F$ is now fixed. Put $q=2^t$. The length estimate gives $B\le 2^{8t}$ for $t\ge13$, so $|F|q(q-1)<2^N$. By [simultaneous coverage](#simultaneous-affine-coverage-after-a-deletion), choose an affine map $g$ and a point $w$ such that every filter containing $w$ sees every label on points other than $w$.

For a source input $x$ construct a formula in $y$ with truth condition

$$
[y=w]\ \lor\
\left(\left(\bigvee_i[g(y)\in T_i]\right)
\land\bigwedge_i\left(x_i\lor\neg[g(y)\in T_i]\right)\right).
$$

The first disjunction inside the parentheses rules out unused labels. Each $x_i$ occurs just once, as a constant data bit. Everything else is fixed as $x$ varies. Every formula has witness $w$.

* On an independent input the only witness is $w$. Every successful index contains it.
* On an input containing an edge, every filter containing $w$ has a second witness with that edge's label. Every successful index excludes $w$.

Relabel the selector terminals by membership of $w$ in the returned filter. The [machine transfer](#transfer-to-machines-with-shared-states) produces a graph decision program on the same states with no increase in rereads. The graph lower bound applies.

### What the argument measures

The unrestricted graph decision can be computed by a linear-size circuit. The lower bound measures access to the encoded instance. It gives no separation for unrestricted circuits or P versus NP. It also depends on fixing the list before choosing $g,w$. One cannot apply it directly to filters observing subsequently introduced gate variables.

[Dell, Kabanets, van Melkebeek and Watanabe](https://pages.cs.wisc.edu/~dieter/Papers/isolation-full.pdf) study circuit transformations for witness isolation, including randomized nonuniform procedures with high success probability. [Ben Daniel](https://arxiv.org/abs/2610.11432) studies randomized transformations allowed to choose explicit affine filters from the input description under an affine solution-set promise. The present theorem is unconditional in a deterministic restricted-access model. It permits arbitrary fixed filters, asks for an index and uses ordinary satisfiable formulas. No priority claim is needed for the elementary projection or the isolation argument.

### Proof map and verification

All sources below are in [WitnessRigidity](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity).

| Mathematical obligation | Lean source |
| --- | --- |
| Exact-one success, characterization of all-answer decoders with a common witness | [IsolationAnchor](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationAnchor.lean) |
| Label each edge and keep each vertex row sparse | [IsolationTable](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationTable.lean) |
| Theorem for any representation admitting these encodings | [IsolationTransfer](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationTransfer.lean) |
| Bit addressing, padding, prefix uniqueness and occurrence accounting | [ProbeRows](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeRows.lean), [PrefixFormula](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixFormula.lean), [PrefixScheme](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixScheme.lean) |
| Balanced parity, equality, membership, one-use guards | [PrefixParity](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixParity.lean), [PrefixTests](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixTests.lean), [PrefixGuards](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixGuards.lean) |
| Finite theorem for all sufficiently large even source sizes | [PrefixSelection](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixSelection.lean) |
| Replication bound at the same dimensions | [ReplicationPrefix](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationPrefix.lean) |
| Explicit physical length, polynomial lists and both arity choices | [PrefixScale](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixScale.lean), [PrefixPolynomial](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixPolynomial.lean) |

From the Lean project run

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PrefixPolynomial
lake env python3 -B ../../tools/witness-rigidity/replay.py PrefixSelectionAudit PrefixPolynomialAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/formulas.py
~~~

The independent control uses two disjoint edges, one label bit and three assignment bits. For each of 16 affine maps, eight common witnesses and 16 source inputs it serializes and parses the formula and checks the truth table by a direct edge test. It checks all four physical address changes, then all 256 individual filters. Of 32,768 columns across maps and common witnesses, 28,144 meet the coverage condition and 4,624 yield a collision between opposite decisions. There are 189,952 successful outputs. This small control tests the reduction and its failure mode. Its graph is not used for an asymptotic lower bound.

## Existence of short valid lists

For any family of at most $2^B$ subsets of the $N$-bit cube, a single list of $8(N+2)(B+1)$ affine filters has a successful index for every nonempty member. Empty affine fibers are allowed. For the square-logarithmic dimension above, the list fits within $B^2$ for all sufficiently large $v$. Thus the restricted selector lower bound applies even to lists that cover every satisfiable formula in the domain.

The argument is the classical [Valiant–Vazirani isolation estimate](https://pages.cs.wisc.edu/~dieter/Papers/isolation-full.pdf) with finite averaging. For a set of size $s>0$ take $q$ the least power of two at least $2s$. For the number $X$ of points mapped to zero, use $2X\le X^2+[X=1]$ and the two moments from the deletion argument. Since $2s\le q\le 4s$, the probability of one hit is at least $1/8$. Group sets by their value of $q$. In each group some seed covers at least an eighth of the remaining sets. After $8(B+1)$ choices the number missed is below one, since $2\cdot7^8<8^8$. The list is fixed independently of the input. The existence proof makes no uniformity claim about the choice of seeds.

[LabelSingle](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelSingle.lean)
and [LabelList](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelList.lean)
give the estimate and the covering argument.
[IsolationList](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationList.lean)
applies them to an arbitrary relation.
[PrefixValidity](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixValidity.lean)
combines validity, dimensions and the state bound in `Scale.nonvacuous`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PrefixValidity
lake env python3 -B ../../tools/witness-rigidity/replay.py PrefixValidityAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/validity.py
~~~

The frequency control checks every nonempty subset of the Boolean cubes of dimensions zero through four, counting affine systems by their zero fibers. At dimension four the smallest success fraction is $7271701/33554432$. It also checks 120 combinations of the dimension parameters.

## Which input representations preserve a reread bound?

A machine probes physical addresses. Some contain constants. Others contain a source bit or its negation. A change of representation may create several addresses for the same source bit. Count a reread whenever an address occurs again on the same run.

## An exact conservation law

Let $h$ be a list of physical probes, $T(h)$ the corresponding list of source probes after erasing constants and $F(h)$ the subsequence of probes to fixed addresses, retaining their physical names. Write $r$ for length minus the number of distinct addresses. For a finite set $U$ write $d(U)$ for the number of distinct varying addresses in $U$ minus the number of source addresses they name. Then

$$
r(T(h))+r(F(h))=r(h)+d(\operatorname{supp}h).
$$

Indeed the two lists on the left split the length of $h$. Their supports together lose exactly the copies counted by $d$. For histories contained in $U$, the best uniform bound on the increase is $d(U)$. One pass through $U$ attains it. Thus **different varying addresses must refer to different source bits** precisely when the representation preserves the reread bound for all histories. This is a characterization of the projection of histories. A machine might have another implementation with shorter histories.

There is also an exact chain rule. If $q$ projects physical addresses to intermediate ones and $p$ projects those to source addresses, first charge $q$ on the addresses that survive both maps. Add the cost of $p$ on the intermediate support. Charging $q$ on all addresses can overcount. For example, two copies of a bit that is subsequently fixed cause no source reread.

## Transfer to machines with shared states

For each state, follow fixed queries until reaching a terminal, a varying query or a cycle. Inspecting at most the number of states suffices. A fixed cycle becomes a rejecting terminal with no original output. At a varying query the new transition reads the source bit and compensates for its sign. The state type and initial state stay unchanged.

A translated terminal reports an original state $z$ with history $u$ exactly when the original computation halts at $z$ with some history $h$ and $T(h)=u$. The iff excludes the rejecting terminals introduced for divergence. This gives the full set of possible acceptance budgets even in the presence of merging, skipping and loops.

Suppose $A(x)$ is the set of permitted answers on the encoding of $x$. A fixed Boolean label on answers decides a predicate $P$ for every allowed answer iff $A(x)$ and $A(y)$ are disjoint whenever $P(x)$ and $P(y)$ differ. Coverage is a separate condition. For a selector that always halts correctly on the encoding, take $P$ to be independence in a [hard host graph](../circuits/splice/README.md). If its reread bound plus the copy charge is at most $\\lfloor n/10000\\rfloor$, the selector needs at least $2^{\\lfloor n/D\\rfloor}$ states. Here $n$ counts vertices, $D$ is the constant in `SkipHosts.all_large`, and the decoder can be built into the output labels. The sharper history theorem only needs termination and the budget on independent inputs, together with correctness whenever a computation halts.

The [syntactic read-$k$ model](https://www.cs.toronto.edu/~bor/Papers/lower-bounds-read-k-times-branching.pdf) limits each variable on a path. Here we count the total excess on actual runs. One address can consume the whole allowance. The graph predicate has linear-size Boolean circuits. The state bound by itself has no implication for unrestricted circuits or P versus NP.

## Proof map

| Source | Results |
| --- | --- |
| [ProbeProjection](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeProjection.lean) | Signed substitutions, composition and `conservation` |
| [ProbeProjectionLoss](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeProjectionLoss.lean) | `duplicates_comp`, `optimal`, `safe` |
| [ProbeHalt](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeHalt.lean) | Unique histories, stationary padding and `within_iff` |
| [ProbeSilent](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeSilent.lean) | First exit and finite cutoff |
| [ProbePullback](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbePullback.lean) | Same-state simulation and forward direction |
| [ProbeRestore](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeRestore.lean) | `reports_iff` and `cost_iff` |
| [ProbeDecision](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeDecision.lean) | Relational selection, `decodes_iff` and relabeling |
| [ProbeTransfer](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeTransfer.lean) | `hard_histories`, `hard_selector`, `hard_separate` |

## Reproduction

From `lean/mettapedia` with the pinned dependencies available, run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ProbeTransfer
lake env python3 -B ../../tools/witness-rigidity/replay.py ProbeProjectionAudit
cd ../../tools/witness-rigidity/compatible/priced/isolation
python3 -B probes.py
```

The independent control checks 164,592 compositions with histories up to length six and 2,986,848 runs on all machines with one to three states, two physical addresses and two source bits. It distinguishes 289,440 terminal computations, 781,120 runs ending in a fixed cycle and 1,916,288 runs with a cycle containing a source query. Terminal identity is checked before any Boolean labeling.

For a combined declaration audit from `lean/mettapedia`, run

```sh
audit=../../tools/witness-rigidity/compatible/priced/isolation/audit.py
lake build $(python3 -B "$audit" --targets)
lake env python3 -B "$audit"
```

## Simultaneous affine coverage after a deletion

[For unrestricted maps](post/README.md) the exact threshold for obtaining at least one such point on every list is $M>Kq$, where $M$ is the size of the universe. This section gives a quantitative guarantee with a single affine map.

Let $Y$ be a Boolean cube of dimension $N$. Fix any $K$ subsets $S_j$ of $Y$, possibly empty, and a finite abelian group of $q\ge2$ labels. There is one map

$$
g(y)=b+\sum_{i:y_i=1}a_i
$$

such that **all but at most $Kq(q-1)$ points** $d$ satisfy the following condition simultaneously for this map.

$$
\forall j,\quad d\in S_j\ \Longrightarrow\ g(S_j\setminus\{d\})=\text{the whole group}.
$$

For $q\ge3$ the [exact collision bound](coverage/README.md) improves the exceptional count to $K(q-1)^2$, even under the weaker assumption that distinct points collide with probability at most $1/q$.

In particular $Kq(q-1)<2^N$ suffices for a joint choice of $g,d$. The subsets precede the choice. The test only concerns subsets containing $d$. It does not impose surjectivity on arbitrary small subsets. For binary labels the threshold is sharp, even allowing all functions as maps. At $2^N=2K$, partition the cube into pairs. Deleting any point leaves a singleton in its pair.

### Proof

Take coefficients uniformly and independently, including the offset. Evaluation at one point or at two distinct points is a surjective homomorphism in the coefficients. To prescribe two outputs use just the offset and one coordinate on which the points differ. Translation identifies the fibers, including over groups of composite order.

Fix a label and a set of $m$ remaining points. For the number $X$ of hits, put $t=q-1$ and $a=m+t$. Then $qE X=m$ and $q^2E X^2\le ma$, using only pairwise upper bounds for the same label. The inequality

$$
a^2[ X=0 ]+2aqX\le a^2+q^2 X^2
$$

gives $a\Pr[X=0]\le t$. Apply this separately to the $s$ deletions from a nonempty set of size $s$. Since $a=s-1+t\ge s$, their total failure probability for this label is at most $t$. Sum over the requests and average over the maps. The same proof allows any prescribed subset of candidate deletions, with the same absolute loss bound, and any collection of $J$ individual set-label requests, with loss at most $Jt$.

[Alon, Dietzfelbinger, Miltersen, Petrank and Tardos](https://theory.stanford.edu/~trevisan/cs174/linearhash.pdf) study coverage of a fixed set under random linear maps. The point here is counting deletions across a precommitted family. The second-moment technique is classical. A good threshold for coverage of one set with constant probability need not give the needed sum over deletions.

### Formal dependencies and checks

[LabelMoments](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelMoments.lean) gives the two integer moment bounds.
[LabelDeletion](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelDeletion.lean) sums the miss estimate over a set.
[LabelRequests](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelRequests.lean) averages over a family of requests.
[LabelAffine](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelAffine.lean) supplies the regularity assumptions.
[LabelReserve](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelReserve.lean) gives the joint choice and
[LabelSharp](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelSharp.lean) the binary boundary.

From the Lean project run

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LabelSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py LabelCoverAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/labels.py
~~~

The independent control enumerates all subsets of the eight-point cube, every coefficient tuple and every target label for the cyclic groups of order two, three and four and the Klein four group. This gives 594,688 set-map-label tests. Over the 32,896 unordered pairs of binary filters with repetition, the largest minimum number of failed deletions is four. Keeping only uniform single-point marginals permits random constant maps, which fail on the full cube.

## How many templates must be fixed in advance?

Suppose a template consists of a point $d_i$ and a labeling $g_i$ of a common finite witness domain. Call it successful against a family of filters if, whenever a filter contains $d_i$, the other points in that filter realize every label under $g_i$. Fix all templates before the filters are given. For every choice of $K$ filters, we want at least one template that succeeds against all of them.

With unrestricted domain size and $K\ge1$, the minimum number of templates is

| Alphabet size $q$ | Number required |
| --- | --- |
| Two | Exactly $2K+1$ |
| Fixed $q\ge3$ | $\Theta_q(K\log K)$ as $K$ grows |

The same conclusions hold for linear maps from a Boolean cube to a binary vector space when the alphabet has power-of-two size and witness dimension may grow with the number of templates. The proof uses one coordinate per template. This is a result about simultaneous coverage, a sufficient condition for the graph reduction. Failure of coverage alone does not preclude other reductions.

### Equivalent coloring problem

Color the template indices with $K$ colors. For every coloring we must find a center $i$ that sees every label on points $d_j\ne d_i$ from its own color class, using the directed labels $g_i(d_j)$. Indeed, take as filters the sets of points of each color. Conversely, if every template fails, color each index by one filter that blocks it. Every color class then lacks such a center. This argument allows repeated deletion points.

Consequently, only the directed matrix on the chosen points matters. An injection of those points into a larger space preserves the property regardless of the labels elsewhere. Repeated points can be split when arbitrary maps are available. Put distinct points at basis vectors and take the matrix entries as coefficients. This realizes every directed matrix by linear maps.

### Lower bounds

* A filter containing at most $q$ points defeats every template centered there. Group the indices in batches of at most $q$ to get the strict lower bound $Kq$. For two labels linearly order $2K+1$ points. At each center distinguish smaller from larger. A filter defeats at most its two endpoints.
* For $q\ge3$, pick three labels. Each pair of indices omits one of them in both directions. Among $64^r$ indices there are $r$ omitting the same label on all directed pairs. To see this, choose a pivot and keep a quarter of the indices on which the pivot edges omit one common label. This is possible by pigeonhole after removing the pivot. Repeat for $3r$ pivots, retaining the chosen missing label at each step. Some label occurs at least $r$ times. The points of those pivots form a single blocking filter.
* Thus if $64^r+k\le K$, then **more than $kr$ templates are necessary**. Remove batches of $r$ until fewer than $64^r$ indices remain and use singleton filters on the rest. In particular take $k=\lfloor K/2\rfloor$ and $2\cdot64^r\le K$.

### Upper bound

Use $m$ distinct centers and choose each directed entry independently and uniformly from $q$ labels. A fixed set of $n+1$ rows has probability at most

$$
\left(q\left(\frac{q-1}{q}\right)^n\right)^{n+1}
$$

of having every row miss a label on the other points in the set. This uses independence across rows, so the two directions of an edge are separate choices. If $mq(q-1)^n<q^n$, a union bound over the sets leaves a matrix without this obstruction. No filter can defeat more than $n$ indices, since any $n+1$ defeated indices would themselves form such a set. Take $m=Kn+1$ and $n=q(4\lceil\log_2(Kq)\rceil+4)$. The inequality follows from $2(q-1)^q\le q^q$.

The lower argument is a three-color Ramsey bound applied to the missing labels. The upper argument uses a first moment over directed rows. The [survey of Conlon, Fox and Sudakov](https://people.math.ethz.ch/~sudakovb/ramsey-survey.pdf) gives context for the classical methods on undirected colorings.

### A bound for fixed small dimensions

Let the witness domain have size $M$. If $M\ge2Kq(q-1)$ and the label family satisfies the two moment hypotheses above, at least half the pairs of a map and a deletion work against any fixed list. There are $2^{MK}$ lists. The same covering argument as for the isolating filters gives a preselected family of size $8(MK+1)$. This applies to affine labels with no enlargement of the witness dimension.

### Formal dependencies and checks

| Obligation | Modules |
| --- | --- |
| Finite preselection with the original dimension | LabelBank |
| Small groups and optimal ordered cuts | LabelBlocks, LabelOrdered |
| Common missing labels and the obstructing cover | LabelPivot, LabelRamsey, LabelCoverLower |
| Independent directed entries and logarithmic estimates | LabelRandom, LabelCoverUpper, [LabelLogarithm](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelLogarithm.lean) |
| Equivalent coloring problem and linear realization | [LabelColor](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelColor.lean), [LabelBasis](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelBasis.lean) |

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LabelBasis
lake env python3 -B ../../tools/witness-rigidity/replay.py LabelLogarithmAudit LabelBasisAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/banks.py
~~~

The control compares the coloring and filter criteria on 9,216 cases including repeated centers, tests 32 thresholds for ordered cuts and checks 1,300 dimension inequalities. With two filters it also enumerates cyclic rules up to relabeling. At seven centers and three labels, 33 of 90 rules attain the lower bound. At nine centers and four labels, none of 1,701 cyclic rules do. This last finite test leaves noncyclic matrices unrestricted.

## Fixed addresses before the filters are chosen

For every fixed degree $d$ and all sufficiently large even $v$, use $N=t^2$ witness bits as in the main theorem, with twice the prefix capacity. The physical length $B'$ is at most $12000vt^6$. Set $K=(B')^d$.

There is a family of at most $1280000K^2v^2+8$ templates such that

1. All templates use the same positions and sources for their varying bits. All encoded formulas are satisfiable.
2. **For every list of at most $K$ filters, there exists a single template** on which the exponential state lower bound holds. Even a machine specialized to that template must meet the bound if it returns a successful index for every source input within the allowance.

This is stronger than fixing all the constant bits after seeing the list. The order of the final two quantifiers matters. One fixed template with a common witness can be defeated by adding a filter consisting of that point alone.

### Why these dimensions suffice

Let $q=2^t$ and $h=\lceil\log_2(2Kq(q-1))\rceil$. For the chosen parameters $h\le N$. Restrict attention to the $2^h$ witnesses extended by zero on the remaining coordinates. On this subcube use the preceding preselection bound with $M=2^h$. Extend each affine map by zero coefficients and its deletion point by zeros. Only the equality test must check the full witness. The edge branch may also accept points off the subcube. Extra witnesses there cannot erase a second witness already present in the filter. Since $q<200v$ and $2^h<4Kq(q-1)$, the displayed family size follows.

Pad every fixed predicate of size at most $s$ to exactly $s+2$ symbols by conjoining a true formula of the required size. A constant with a suitable number of negations realizes every positive filler length. The only parameter occurrences are the guarded constants. The padded tests make their addresses identical across the whole family.

### Proof map and verification

[LabelSubcube](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelSubcube.lean)
extends the maps from a smaller cube.
[PrefixLayout](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixLayout.lean)
and [PrefixAligned](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixAligned.lean)
fix the probe positions.
[PrefixBank](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixBank.lean)
transfers the state bound on a single template.
[PrefixSubdimension](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixSubdimension.lean)
handles smaller lists and the explicit size estimates.
[PrefixFixed](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixFixed.lean)
gives the final quantifier order in `Scale.fixed_large`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PrefixFixed
lake env python3 -B ../../tools/witness-rigidity/replay.py PrefixFixedAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/aligned.py
~~~

The control aligns the same four varying symbols across 128 templates. It verifies all 32,768 combinations of template, source input and witness, including 4,096 accepting witnesses outside the chosen subcube. The dimension test checks 702 parameter pairs.
