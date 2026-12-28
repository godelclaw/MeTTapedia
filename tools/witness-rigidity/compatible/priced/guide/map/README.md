# Theorem dependencies and limits of transfer

[Guide](..) · [Commit register](../commits.tsv) · [OpenGoat records](../open)

Numbers refer to rows of the register. A path below follows the mathematical argument. The `imports_from` column gives the actual cross-commit source edges, including revisions. The linked articles give proof-level dependencies, controls, comparisons with prior work and source links.

## Where to start

| Question | Results to read in order | What could invalidate the transfer? |
|---|---|---|
| Can a witness be dropped? | [2–4](../..) → [29–32](../../rounds) → [62](../../selection) | A later test separates histories or a substitute must be fixed too early |
| Does repetition keep the saving? | [5–6, 10](../..) → [57–59](../../rates) | The tests cannot be realized independently or a shared charge remembers a long prefix |
| Can rank price reused work? | [20](../../networks) → [73–75](../../networks/shared) → [76–79](../../networks/shared/intersection) | Successes overlap or the two sides exchange additional information |
| When do local plans glue? | [102–105](../../agreement/quantile) → [112–113](../../agreement/threshold) → [114–118](../../agreement/coupling) | A conditional event exposes an uncharged reading |
| Can an input be read adaptively? | [122–127](../../circuits/splice) | Histories can reread too many variables or share arbitrary intermediate functions |
| Can many small verifiers avoid ambiguity? | [128–134](../../circuits/restrict) → [135](../../circuits/multiplicity) | A modular counting lower bound of the required size is missing |
| Is the price test affordable? | [140](../../decision/exact) → [141](../../decision/density) → [142](../../decision/order) | An order or an exact numeric answer supplies extra information |

## 1. Representative families, width and capacity

**2 → 3 → 4.** [Private continuations](../..) characterize the worst minimum size over all submenus. Pulling tests back through a transition gives the exact transport criterion on a finite universe. [Execution paths](../../../../../../lean/mettapedia/Mettapedia/GSLT/Dynamics/PricedPaths.lean) instantiate it with two budgets. A forward simulation supplies actual suffixes. The [weakness calculation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessValuation.lean) turns inclusion of nested reports into a count test. These are different uses of the same observer.

**1, 5–11, 40–48.** [Cut spectra](../../../cut-spectra) separate zero-one rank from the least rank with variable nonzero coefficients. [Petersen](../..) uses private columns, a shared deletion proof and a rank-21 realization over the four-element field. [Changing cuts](../../changing) allow different retained rows to use different partitions. [Balanced lifts](../../profiles/lifts) give $D/r_K\ge x^n$ for every $1\le x<(3/2)^{57/92}$ at all sufficiently large sizes, simultaneously over fields. Here $D$ counts distinct nonzero rows. [Recovering lists](../../profiles/recovery), [tags](../../tags) and [full-row leaf cuts](../../profiles/marks/maximum) identify which restrictions make exact extrema possible.

**6 → 57 → 58 → 59, 62.** [Groenland et al., Lemma 7.1](https://arxiv.org/abs/2312.03859) already yields the induced-matching rate bound from one triangular pattern. The [finite level calculation](../../rates) tracks arbitrary static price schedules and a fractional penalty for changing orders. For additive entry costs, optimizing over row shifts gives tropical rank by a strict assignment certificate. Discretizing a strict margin gives equality of the shifted and unshifted rates. Prefix-dependent charges can destroy that equality. The [Helly capacity manuscript](https://hexagonmath.org/pdf/2612.04737v1) motivates comparing the quantifier over offers with the problem of covering prescribed columns. The two maxima can differ. The [cost of committing early](../../selection) measures what happens when the replacement itself must precede the continuation.

## 2. Communication and shared computation

**20, 64, 67 → 73 → 74 → 75.** State $i$ has a local acceptance matrix of rank $r_i$ over a field. Each side can disable the state and compute its own letter. If every possible set of simultaneous successes belongs to a downward closed family $F$, the [sharp bound](../../networks/shared) on the rank of the disjunction is

$$
\sum_{\varnothing\ne T\in F}\prod_{i\in T}r_i .
$$

Inclusion–exclusion gives the upper bound. Independent enabling sets and letters realize equality. With three services and two price levels, [the same example](../../networks/shared/budgets) has witness width 3, rank 14 with a common budget and rank 26 with separate budgets. This counts states at an interface, allowing arbitrary reuse inside each side.

**76–79, 91–96.** [Common-item certificates](../../networks/shared/intersection) lead to an [exact disjoint product count for uniform Tribes](../../networks/shared/intersection/intervals/optimum). The [lifted four-vertex problem](../../networks/shared/budgets/protocols/search) distinguishes 512 clause leaves from [seven bits for vertex search](../../networks/shared/budgets/protocols/search/vertex). The [fractional obstruction](../../networks/shared/budgets/protocols/search/fractional) limits the signed method on a larger graph. The [six-bit parity calculation](../../networks/shared/budgets/protocols/search/parity) reduces the partition optimum of 40 to small finite checks. Compare [de Rezende et al. on monotone composition](https://arxiv.org/abs/2007.02740). Any use for a circuit must explain why a shared gate incurs the claimed cost when several transcripts visit it.

## 3. Local agreement, colouring and v13

**102 → 103 → 104, 105.** With ordered alphabets, [closure under coordinatewise minimum and maximum](../../agreement/quantile) characterizes preservation under common quantiles. [Submodular prices](../../agreement/quantile/prices) permit simultaneous loss bounds. For equality modulo a family of partitions, every locally balanced network glues exactly when all blocks are intervals in one order. The [universal two-answer test](../../agreement/partitions) detects failure. Hierarchies admit such an order. Even agreement on every single-request law leaves correlations undetermined. Compare the general [symmetric fractional polymorphism criterion](https://arxiv.org/abs/1311.4219).

**106–109.** [Local colouring](../../agreement/colouring) uses distance truncated at four. At levels five and six that observation suffices for girth at least nine and fails universally at eight. The scope of the negative result is the specified observation. [Signed extension](../../agreement/signed) and [integer denominators](../../agreement/signed/cost) separate additive consistency from positivity. Exact integer tables complement the formal transfer lemmas. See [Ciardo and Živný](https://arxiv.org/abs/2203.02478) for the tensor perspective.

**110–118.** For public mismatch $O$ and conditional error $I$, [four scalar prices](../../agreement/coupling) suffice and each can be necessary. They are $O,I,O+I,O+2I$. The [three-atom theorem](../../agreement/threshold) decides when sorting preserves a budget, even in a finite lattice. [Conditional tests](../../agreement/threshold) and [recovery of hidden observations](../../agreement/refinement) feed the five v13 demand forms. For a valid coupling and a nonempty unsupported gauge set, universal direct sorting of both gauge families on a positive prefix event requires both prefixes to contain their full phase supports. Restoring hidden conditional laws is a separate operation.

**117–121.** [Fair binary vectors](../../agreement/cube) explain why checking one bit at a time works with sufficiently many conditioning windows. [Rooted packing](../../agreement/packing) provides the allocation bound when some tests fail. The [v13 application](../../agreement/coupling) needs closure under extending the prefixes. Two fair but identical bits at the initial prefix show why.

## 4. Proof complexity and interpolation

**8 → 97, 98 → 99 → 100, 101.** A pulled-back line is a single comparison exactly when its accepting rows are nested. The [comparison test](../../networks/shared/budgets/protocols/comparison) reduces uniform preservation of Boolean affine thresholds to three-literal probes. Given $m$ local assumptions justifying the substituted axioms, an $n$-line [semantic refutation](../../networks/shared/budgets/protocols/pullback) then transfers with $m+n$ lines, keeping repeated parent references. [Private inputs](../../networks/shared/budgets/protocols/pullback/private) and [one repeated clause chain for all splits](../../networks/shared/budgets/protocols/chain/graph) test the assumptions. The comparison criterion concerns this substitution and proof sequence. Other proofs can avoid it. Compare [proof complexity and lifting](https://arxiv.org/abs/2001.02144), where the destination model and its cost differ.

## 5. General circuits, tensor networks and ambiguity

**117 → 122–127.** For [pairs of adaptive histories](../../circuits/splice), let $P_{ab}$ be their selected mass, bounded by $C\mu_a\nu_b$ for two probability vectors. Two pairs are partners if both crossed pairs are allowed. If each supported pair has partners of absolute mass at most $L$, two Cauchy–Schwarz steps give $(\sum P_{ab})^3\le C^2L$. Accounting for inconsistent reads and skipped vertices yields [an exponential state bound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipHostsLower.lean) for deterministic branching programs under an accepting-run reread bound. Compare [Razgon](https://arxiv.org/abs/1411.0264) and [Xiao and Huang](https://arxiv.org/abs/2612.38952) on different access models. The same graph predicate has a linear Boolean circuit.

**134 → 135.** The [multiplicity theorem](../../circuits/multiplicity) allows a general shared binary gate basis. Assume that counting a Boolean $D$ modulo a prime $p$ takes more than $b$ AND, OR, NOT gates plus auxiliary bits. Let complete and sound verifiers for the complement cost $s_i$ binary gates and choose prime powers $q_i=p^{r_i}$. If

$$
5+9(1+\lfloor\log_2 p\rfloor)+
\sum_i ((q_i-1)(14s_i+23)+5)\le b ,
$$

then **one** input with $D=0$ forces each verifier's accepting count to be a positive multiple of its own $q_i$. Canonical padding counts each subset of accepting words once. Multiplication forces all divisibility tests on the same input. Arbitrarily many consumers of a gate are allowed. This is a finite conditional theorem. The list application uses [the many-list network bound](https://github.com/openai/math) and [Weis's counting argument](https://github.com/danielweis/list-distinctness-circuits/blob/eea4c995b8693f510be51cb685765864863046fb/main.tex#L141-L161) externally. The deterministic circuit conclusion alone would supply the wrong hypothesis.

## 6. Negation budgets and shared gates

**29–32 → 128–129.** [Batch costs](../../rounds) lead to restrictions on reusing negations. A total verifier using one NOT can require [exactly $\lceil\log_2(2q-3)\rceil$ NOTs for selection](../../circuits/choice) with $q\ge3$ incomparable label codes, all different from the all-ones string. Monotone computation is free. On the sharp family every chain alone admits selection with two NOTs.

**130 → 131 → 132–134.** [Restriction accounting](../../circuits/restrict) charges frozen essential inputs even with shared gates. Let a Boolean function depend on all $m$ bits and take values zero and one at the respective endpoints. If a nontrivial threshold of $b\ge 2^q$ disjoint copies costs $s$ binary AND or OR gates and at most $q$ NOT gates, one copy has a monotone implementation with at most $s-(b-1)m$ binary gates. The copy threshold is sharp. Compare [Kardeş](https://arxiv.org/abs/2612.00464). The [nested tests](../../circuits/layers) characterize polynomial binary size under a logarithmic negation allowance. [Multiple outputs](../../circuits/transcripts) must share a phase. A cheap phase for every output separately may fail that requirement.

## 7. Ordered algebraic computation

**20–28.** [Nisan's prefix criterion](../../prefixes) computes exact ordered product width over a field. Over a general commutative ring the [coherence gap](../../coherence) can be $q^h$ on $4h$ letters from a $q$-symbol alphabet, even with one-coordinate factors at every bipartition. [A central letter](../../central) and [shared constants](../../advice) constrain different products. Compare [Raz on noncommutative arithmetic circuits](https://arxiv.org/abs/2612.06725). An order fixed by the polynomial, a reading order and an arbitrary circuit topology impose different constraints.

**12–19, 22, 33–39, 49–56, 60–61.** [Leading signs](../../laurent), [phase groups](../../phases) and [laminar minors](../../laurent/laminar) bound the support needed by a dependence. [Integer weights](../../weights) can have exponential magnitude. [Permutation label checks](../../permutations) distinguish orbit counts from rank proofs. For sign on triples, [four blocks](../../cubics) require nine terms and [five](../../cubics/five) require fourteen. The latter uses Schur products, puncturing and a separating cubic. These term counts assume products of the specified local vectors.

**63–72, 80–90, 93.** The [linear test for border points](../../permutations/packing/transfer) gives a characteristic-zero lower bound of $(16/25)(5/4)^n$ on the number of [masked determinants](../../permutations/subsets) for the permanent. A different model, ordinary [integer row tensor rank](../../permutations/frames/integer), gives $2^n-n$ for every odd scale by reduction modulo two and an integral construction. [Exchange matchings](../../permutations/chains/matching), [subset programs](../../permutations/edges/subset) and [partition masks](../../permutations/blocks/masks/unique) record which terms may be shared or weighted. Unrestricted arithmetic circuits can escape all three term counts.

## 8. Uniformity, representation and the cost of observation

**107 → 136 → 137 → 138.** [Interpolation through a weight bound](../../circuits/multilinear) uses signed marginal equations to localize powers lost on the Boolean cube. The Hamiltonian-cycle application states its [external formal polynomial hypothesis](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/Statement.lean#L18-L41) explicitly. Boolean agreement alone cannot verify a formal polynomial identity. In characteristic two, [a single table](../../circuits/coincident) can give both values and multilinear coefficients. For all tables on $n$ bits, with $h$ extra bits and a fresh charge for each output, [the exact read bounds](../../circuits/queries) are $q\ge1$, $(2^h-1)q\ge 2^n-1$ and total cost at least $3^n$. The same extension attains both minima when feasible. Caching across outputs changes this cost model.

**130 → 139.** [Projection advice](../../circuits/advice) prices which free wire to return. For $k$ targets under uniform independent inputs, one advice symbol serves them with optimal worst-target correlation $2^{1-k}\binom{k-1}{\lfloor(k-1)/2\rfloor}$. This allows randomized responses and unlimited internal work. A sequence chosen against a list of programs need not define a language in NP.

**140 → 141 → 142.** [Decision memory](../../decision/exact) admits a price dual even for infinitely many requests. The [density theorem](../../decision/density) finds every necessary direction of a fixed finite menu in the weighted hypergraph model. [Revealing order](../../decision/order) then prices advice, adaptive tests and errors on one fixed family. Compare [Blackwell order with restricted actions](https://arxiv.org/abs/1401.3146), [density](https://chekuri.cs.illinois.edu/papers/densest-subgraph-soda22.pdf) and [linear decision trees](https://people.csail.mit.edu/rivest/pubs/YR80.pdf). The exponential lower bound charges access to pass bits. It disappears when exact numeric replies are free.
