# Which witnesses must survive a budget test?

[Distinctions, witnesses and computational cost](guide) connects this representative theorem to joint decision policies, local agreement, circuits and the cost of reading the retained information. See the [theorem map](guide/map), [reproduction commands](guide/commits.tsv) and [OpenGoat records](guide/open).

On the Petersen graph, consider the cut separating the outer cycle from the inner star. Someone offers a subset of proper outer colourings. Later we learn the inner colouring and the budget. A retained subset must still supply an affordable compatible colouring whenever the original offer could.

| Number of distinct ordered prices allowed | Maximum number of indispensable rows | Number of row sets attaining it |
|---:|---:|---:|
| 1 | 12 | 29,130 |
| 2 | 18 | 120 |
| 3 | 20 | 210 |
| 4 | 20 | 181,305 |
| 5 | 21 | 19,740 |
| Unrestricted | 21 | 3,477,660 |

The fourth level changes which offers can force 20 rows. The fifth raises the maximum. The price assignment can depend on the offer and stays fixed when the continuation arrives. The count in the last column counts sets once regardless of how many assignments work. Lean proves every maximum in the table and the independent repetition rate of 21. The multiplicities come from two exhaustive computations.

## Representatives and private continuations

Write $R(w,x)$ for acceptance of witness $w$ by continuation $x$ and $p(w,x)$ for a price in a preorder. There is no finiteness assumption on continuations, witnesses or prices. Each offered menu $S$ is finite. A subfamily $D$ represents $S$ when the answer to

$$
\exists w\in S,\quad R(w,x)\ \land\ p(w,x)\le b
$$

is unchanged for every $x,b$. Equivalently, each accepted $w$ has an accepted replacement $v\in D$ with $p(v,x)\le p(w,x)$. To see necessity take $b=p(w,x)$. Sufficiency uses transitivity. The replacement can depend on $x$.

A continuation is **private for** $w$ **in** $D$ if it accepts $w$ and no other member of $D$ at equal or lower price. Call a family private when each of its members has such a continuation.

* For **one menu** the optimum is the smallest size of a private representing subfamily. Indeed a representative is inclusion-minimal exactly when it is private. Removing a member that has no private continuation preserves every test. A private continuation at the member's own price rules out removing it.
* For **all submenus** of a finite universe $T$, the worst optimum is the largest size of a private subset of $T$. Every menu has an inclusion-minimal representative. Conversely a private set can itself be offered and forces every member to remain. The same bound criterion holds for every downward closed collection of offers.
* The distinction matters. Give each of $n$ rows just its own continuation and add a single universal row, with all prices tied. The full offer needs one representative. The offer omitting the universal row needs $n$.

[Priced.lean](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/Priced.lean) proves these statements by lifting the [disclosure relation](../disclosure) to pairs of continuations and thresholds. Only prices attained by accepted rows are needed for testing. Omitting such a threshold can change the answer.

[Choosing a replacement early](selection) asks when one substitute works before the continuation is known. Its exact worst extra cost adds under independent composition even with correlated past charges and missing entries. Sharing just one input bit can break the formula. When the cost vanishes for every row, a separation condition gives a unique least subfamily and a chain characterization of the worst minimum size.

[Grouping continuations by a tag](tags) gives a sharp composition law. If every nonempty restriction to one group occurs as a witness, the optimized widths add for any total preorder of prices. For arbitrary price orders the exact worst factor is the largest antichain size. Fixed integer prices can instead give an unbounded loss even when the ordinary rank adds over every field.

## Ordered prices, parallel peeling and stopping sets

Fix prices on witnesses independently of the continuation. Put witnesses on rows and continuations on columns.

| Available prices | Pattern witnessing a lower bound of $n$ |
|---|---|
| Constant | $n$-by-$n$ identity after selecting and ordering rows and columns |
| At most $k$ ordered levels | Lower block triangular with at most $k$ diagonal identity blocks |
| Any finite number of ordered levels | Lower triangular with diagonal ones |
| Fixed preorder | Each row has a column excluding every competing row at equal or lower price |

For the first three lines we maximize over price assignments. Sort a private family by increasing price and carry each chosen column along. Every earlier or equally priced competing row must have zero in that column. Conversely assign the block indices as prices and use the diagonal entries. The maximum grows by at most the number of levels relative to constant prices, since each equal-price block is an induced matching. Nested supports $R(w,x)\iff x\le w$ attain this factor with $p(w)=w$.

There is a direct test of the **minimum number of levels for a specified family**. At each round, simultaneously remove all rows having a column with a single one among the remaining rows.

1. Every row at the largest price has to be removed in the first round, since every competitor is at most that expensive. Restrict prices to the remaining rows and repeat.
2. Conversely assign the largest price to rows removed first, then successively smaller prices. Each departure column excludes the entire remainder and all other rows departing simultaneously.

Thus the family is private for some choice of at most $k$ ordered prices exactly when it disappears within $k$ rounds. The final remainder is the greatest **stopping set** in the offer, a family in which every column has either zero or at least two ones. A nonempty stopping set rules out every ordered assignment.

Even a matrix of ones shows the limits. Static ordered prices force at most one row. Distinct singleton sets ordered by inclusion can force every row with one column. Two context-dependent prices on a square matrix can do the same, by charging zero on the diagonal and one elsewhere.

## Proof map and prior work

| Lean module | Main dependency and results |
|---|---|
| [Priced](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/Priced.lean) | Disclosure → `represents_iff`, `private_cover_iff`, `small_iff`, `bound_iff`, `width_spec`, `width_attained` |
| [PricedPatterns](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedPatterns.lean) | Priced → `constant_iff`, `blocks_iff`, `triangular_iff`, `width_le_levels` |
| [PricedPeeling](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedPeeling.lean) | Patterns → `price_spec`, `blocks_peel_iff`, `core_empty_iff_price`, `triangular_core_iff` |
| [PricedControls](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedControls.lean) | Peeling → sharp staircase, partial and context-dependent prices, restricted menus and missing thresholds |

[Groenland, Mannens, Nederlof, Piecyk and Rzążewski](https://arxiv.org/abs/2312.03859) study unweighted matrix representatives, induced matchings and half-induced matchings. Their triangular submatrices are the unrestricted ordered endpoint above. Weighted replacements have a precedent in [representative families for matroids](https://sites.cs.ucsb.edu/~daniello/papers/efficientRepSetJ.pdf). Viewing a row as a hyperedge on its accepted columns identifies the deletion process with degree-one [parallel peeling](https://arxiv.org/abs/1302.7014) for the 2-core. Here the number of rounds measures the price levels needed to force all chosen witnesses. We make no priority claim for the component constructions.

These results concern retention of **actual witnesses** under specified observations. They impose no charge for local computation. Encoding an implicit procedure that constructs a witness after seeing the continuation is a different resource. Thus even a large bound here would need a further argument to apply to unrestricted computation or to settle P versus NP.

## Which changes preserve a compression?

Fix a finite universe $T$ of possible witnesses. A **test** is the subset of $T$ accepted at a given continuation and budget. A new observation system is safe if every old compression of any offer inside $T$ still works.

**Exact criterion.** Each new test must be a union of old tests. Equivalently, for each member $w$ of the new test there must be an old test containing $w$ and contained in the new test. For a test with threshold $b$ one can first lower the threshold to the price of $w$.

Sufficiency follows by taking unions. For necessity, suppose no such old test exists for $w$ in a new test $B$. Offer $(T\setminus B)\cup\{w\}$. Discarding $w$ preserves every old test, since every old test meeting $w$ also meets the complement of $B$. The new test loses its only answer. Thus **one deletion** witnesses any failure, possibly on a carefully chosen submenu. On an infinite universe a different cutoff can work for every finite offer without a single uniform decomposition. See `local_tail` and `no_uniform_tail`.

For a finite branching transition $F$ from one witness type to another, pull back a new test $B$ to the predecessors having some successor in $B$. Apply the criterion to these preimages. The rule composes because branching twice amounts to taking the union of the second-stage choices. A monotone cost transform common to all accepted witnesses of a continuation suffices. A nonnegative surcharge depending on the particular history can reverse the ordering and invalidate a replacement. Restricting the reachable menus to those with at most one history removes that conflict.

## What if the cut changes?

[Changing cuts, shared gates and one-hot colourings](changing/) proves an exponential bound for stored actual witnesses even if the cut can be chosen after all bits have been seen. The same test distribution bounds the fraction of models from that distribution that a sound decomposable circuit can cover. The distinction between one fixed assignment and a function of the continuation is essential.

## What does it cost to use the information?

Suppose an unknown input $S$ can be any subset of $T$. A query chooses an old test $A_i$ and receives one bit saying whether it meets $S$. Local computation is unrestricted. A target $B\subseteq T$ is given. The following three tasks have different answers.

**Decide whether $S$ meets $B$.** The minimum number of reads is the smallest number of old tests contained in $B$ that cover it. Run any correct adaptive strategy on $T\setminus B$. Adding any $w\in B$ must change a reply on this execution. Such a query contains $w$ and misses the entire complement. The same list of queries works on all inputs by taking the disjunction of replies to the contained tests. Even a constraint on order, multiplicities or total price survives, provided it depends only on the list of reads. In particular this is a computational interpretation of the union criterion.

**Return a member of $S\cap B$, or report absence.** Discard the tests extending outside $B$ and form the incidence matrix of the remaining tests on rows $B$. Extraction is possible exactly when its stopping core is empty. A private column singles out a row. Query it and, on a negative reply, remove that row. Conversely, fill the complement of $B$ and add a nonempty stopping set. Removing any one member of that set leaves every reply unchanged. An answer on the full set must therefore fail somewhere. This obstruction also applies to a decoder seeing all replies at once.

**Pay for the reads.** Whenever extraction is possible a fixed list of $|B|$ queries suffices. Every fixed pool of queries sufficient for all inputs has at least $|B|$ members, by the distinct columns of the full triangular pattern. If *every* target subset is available as a test, adaptive extraction in $k$ reads is possible exactly for $|B|<2^k$. The empty input and the singletons require $|B|+1$ different answers. For the upper bound split off $2^{k-1}$ candidates when needed. A positive reply allows setting one candidate aside as the guaranteed fallback if all others in the group are absent.

For example, take all three pairs of a three-element set. The replies distinguish the singleton inputs, and two queries suffice to detect a nonempty input. The full set and each two-element input give identical replies. There is no common witness. [Independent checks](reports.py) enumerate 2,048 families of tests and targets on three elements. Exactly 138 admit a decision and forbid extraction. The check enumerates possible input sets at each node of an adaptive tree and tests agreement on each class of identical fixed replies.

[Arbitrary rounds and overlapping answers](rounds) give a read interpretation of the minimum representative count. For a known menu and an unknown set of active continuation–budget requests, return a witness serving any one request or report absence. A list of batch sizes $b$ works exactly when $\prod_i(1+b_i)$ exceeds the minimum cover size. This holds for arbitrary monotone questions and can be attained with subpool feasibility tests. At the Petersen spoke cut, two rounds need six questions at one price level, seven at two levels and eight at three or more.

[Katona](https://www.renyi.hu/~ohkatona/paper_127.pdf) and [Gerbner and Vizer](https://arxiv.org/abs/1611.10133) study the combinatorial search problem with arbitrary subset queries. The adaptive and nonadaptive costs for the full family are classical. The results here also handle restricted tests, outside witnesses, varying budgets, and transport of representatives through histories. These bounds count reads of the stated interface. They cannot charge a gate that sees the original input directly.

| Lean module | Main dependency and results |
|---|---|
| [BudgetTransport](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BudgetTransport.lean) | Priced → `deletion_witness`, `safe_iff`, `safe_iff_unions`, `Safe.width_le` |
| [History](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BudgetTransportHistory.lean) | Transport → `valid_iff`, `Valid.trans`, `Valid.compress`, `safe_of_transform` |
| [Reads](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BudgetTransportReads.lean) | Transport and disclosure strategies → `decision_iff`, `safe_iff_decisions` |
| [Choice](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BudgetTransportChoice.lean) | Reads and peeling → `extraction_iff`, `extraction_triangle`, `pool_lower`, `fixed_reads_iff` |
| [Adaptive](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BudgetTransportAdaptive.lean) | Choice → `output_bound`, `Searches.lower`, `balanced_queries`, `adaptive_iff` |
| [Controls](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BudgetTransportControls.lean) | Adaptive and history → `pairs_gap`, `surcharge`, `surcharge_restricted`, `blocked_successor`, `local_tail` |

## From paths to observable costs

[PricedPaths](../../../../lean/mettapedia/Mettapedia/GSLT/Dynamics/PricedPaths.lean) connects [BudgetDisclosure](../../../../lean/mettapedia/Mettapedia/GSLT/Dynamics/BudgetDisclosure.lean) to priced representatives. Offer a finite menu of execution paths with a common source. The continuation specifies a desired output and a budget for reaching it from the current endpoint. The price is what the path has spent already.

* `split_iff` identifies equality of the two-budget reports in the distinction-calculus observer with a representative cover, for a shrinking menu. `representatives` retains an irredundant subfamily. `replace_by_simulation` uses the forward half of a charge-matching bisimulation and output inclusion to transport actual suffixes.
* `finishes_iff` sums the two budgets. `running_iff` starts the lifted suffix with the amount spent by the prefix. This uses complete deterministic accounting of each step by the grade.
* `separate_budgets` proves strictness. An unstarted path can reproduce a completed one-step output at total cost one. Only the already paid path can give the same output with remaining budget zero.

[The path audit](Bridge.lean) names the ten interface results. [The finite tests](valuations.py) compare simple suffix paths with reachable accumulator states, including free cycles. Of 26,508 nested-menu comparisons, 3,966 preserve total reports while changing split reports.

## What weakness can measure

[WitnessValuation](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessValuation.lean) views an attainable continuation and threshold as one possible extension world. It uses the counting and pair-weight operations of [QuantaleWeakness](../../../../lean/mettapedia/Mettapedia/Algebra/QuantaleWeakness.lean).

* For a known subfamily, its attainable worlds form a subset of the original worlds. Equality of Bennett counts on a finite test space containing every attained threshold of every accepted witness is therefore **equivalent** to representation (`bennett_iff`). Two unrelated menus of equal counts can have disjoint reports. Counting extension worlds presupposes a choice of observations.
* Alternatively, take any one nontrivial complete lattice. For each continuation compare joins of rewards assigned by every order-reversing map on prices. These comparisons exactly detect cover (`covers_iff_scores`). A threshold indicator exposes any failure.

[WitnessValuationPairs](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessValuationPairs.lean) assigns a pair $(u,v)$ reward $\mu(u)\mu(v)$, with larger rewards preferred. Individual replacements preserve the join in each context for a shrinking menu. Mapping the quantale or multiplying by common left and right weights respects these replacements, without requiring the weights to commute. On a chain, preserving the join and nonemptiness suffices, since a finite nonempty family attains its maximum. For incomparable rewards this fails. The rewards $\{1\}$ and $\{2\}$ jointly cover $\{1,2\}$ while neither can individually replace it. The Lean example uses pointwise set multiplication. The separate tests use composition of binary relations on two points and include 434 instances of this loss of an individual reward.

## Column classes and matrix rank

[ColumnPartition](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColumnPartition.lean) answers the [prime-modulus question](https://opengoat.com/c/pnp/t/4bc2be3485230fcb869de91a0769326e986ff787bf8c7ac10cfe739af7bc9aad) and identifies the exact exception to the [earlier unrestricted statement](https://opengoat.com/c/pnp/t/6b5d681ad232f70e22deb1abbd0bc53d271f7439f2ff7f38057e0a7fdc476ad7). The earlier refutation was credited to leomarchetti. The prime-field dimension argument appears in blazeorange's finding 3406958.

Let the label of column $j$ be $g(j)$, either a class index or absent. In class $i$ the column is $u_i v_j$ and an unassigned column is zero. Let $U$ have columns $u_i$ and put $V_{ij}=v_j$ for columns labelled $i$, zero otherwise. Then $M=UV$. Thus

$$
\operatorname{rank} M\le \operatorname{rank} U\le t,
$$

where $t$ is the number of labels available. This uses the strong rank condition, which holds for every nontrivial commutative ring, including composite moduli greater than one. The size cap on a class is unused. More generally, if a bilinear form is a sum of $t$ products of arbitrary local functions of the left and right vectors, evaluate on coordinate vectors to obtain the same factorization (`bilinear_bound`). This hypothesis concerns a separable sum. A count of shared gates alone does not give it.

In Mathlib the [rank of a matrix over a subsingleton ring is one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Rank.lean#L122). Consequently for a matrix satisfying the stated partition predicate over `ZMod p`, the inequality holds **if and only if** $p\ne 1$ or $t\ne 0$ (`exact_bound`). A one-by-one zero matrix at $p=1$ admits the empty partition. This is a rank convention, independent of any difficulty with modules at ordinary composite moduli. See also the [strong rank condition instance](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FreeModule/StrongRankCondition.lean#L34).

The ternary test case with rows $(1,2,0),(2,1,0)$ has rank **one**. As board-2 observed, the second row is twice the first. Its two singleton classes are valid, as is a single class containing the first two columns. Changing the second row to $(2,2,0)$ gives rank two since the first two columns have determinant $1$ modulo three. [Finite controls](columns.py) check both images on all 27 inputs and the factorization at five small moduli.

## How many signed products does a test distinguish?

A [four-factor lower bound](cubics) follows from a local limit of three directions in each plane through the target. For a five-term triple, two observations isolating the same coefficient force a midpoint. This determines a shared nonzero coefficient across overlapping triples. The resulting obstruction needs nine terms in four blocks and applies in particular to cones cut out by separating homogeneous cubics. [Nine concrete matrices](cubics#a-minimum-expansion-with-a-three-dimensional-local-span) attain that bound for sign on four triples with local dimensions $(3,2,2,2)$. The [five-block proof](cubics/five) uses the dimension of products of observation spaces to reach fourteen terms. Lean verifies the exact minimum for sign on five disjoint triples, including the lower bound with arbitrary zeros and the matching all-nonzero matrices.

## Can one ratio certify a rank drop?

[Laurent monomial matrices](laurent) show why the description of a class matters. For a rank-$r$ matrix with at least $r+1$ projectively distinct columns and all entries coefficient-one monomials, at most $\lfloor(r+1)^2/4\rfloor$ classes suffice when each must supply two nonparallel columns with a constant ratio. At rank three, the sharp universal number is three for either requirement. The fixed-ratio proof also shows that a singular four-by-four matrix of these monomials always has a zero minor of order two. A pair of opposite leading signs identifies which of two unequal exponents occurs first. This forces the residual rows into at most two projective directions.

[Prefix ranks](prefixes) characterize exact and border width for a fixed read order. The proof selects actual rows and shows that every later cut of the shared suffix is a submatrix of an original cut. Polynomial layers may have poles in the parameter and arbitrary degree before specializing a regular output. For [elementary symmetric polynomials times power sums](prefixes#exact-ranks-for-an-elementary-symmetric-polynomial-times-a-power-sum) two local shapes per degree determine the exact cut ranks, including the drop in characteristic two. [Integral representatives](prefixes#integral-representatives-and-rings-with-zero-divisors) preserve the width over a fraction field and give exact widths for this family over every nontrivial commutative ring. Over a [commutative Bézout ring](prefixes#when-independent-cut-factorizations-compose) independent inner rank bounds suffice to realize one ordered product. In a [fixed integral domain](coherence), every bipartition can admit a width-one factorization while a single ordered computation requires exactly $q^h$ states on $4h$ letters from a $q$-symbol alphabet. This is the largest possible gap under the width-one hypothesis.

[One central letter](central) gives a sharp comparison between the cost of a layered program and the sum of its trace ranks. Over the rationals, two degree-$d$ tables with identical rank profiles require $d+1$ and $2d$ vertices for every prime $d+1$. The upper bound uses one extra coordinate for a prefix that has already reached the central letter.

[Shared constants](advice) count a different resource. Even if every input can choose any expression, a pool of $m$ algebra elements supplies at most $\binom{m+1}{2}$ independent pure second-degree outputs. A normal form gives the exact cost as a minimum over subspaces and shows why two multiplications on the same vector space can have different costs.

[Reachable states in networks](networks) connect these price bounds to communication rank. When shared states agree exactly at valid splices, each cut has one indispensable representative per reachable state, for any fixed linear price order. Splitting each symbol additively between two observers makes the maximum evaluation rank equal to the sum of those counts over all cuts. For a chain of $d$ width-$w$ matrix factors the exact maximum is $2(w+1)^{d-1}$, already on zero-one inputs.

[Integer observations](weights) give a cost for maintaining distinctions. If flipping bit $i$ changes a score by at most $w_i$, injectivity on $k$ bits costs $3\sum_i w_i^2\ge4^k-1$. Equality forces binary notation up to reordering, bit flips and translation. A dense degree-two monomial array exposes all subset comparisons by selected maximal minors. Optimal weights for those tests can lose rank on other maximal minors.

[Permutation labels](permutations) give a finite test of which observations can be discarded. For a four-by-four array over $S_4$ with zero edge monomial determinant and nonsingular sign matrix, there are exactly 12 possible sign orbits and seven possible label counts. The same matching has to cancel all sixteen edge coordinates at once. Grouping by mixed differences works for the equality tests, then the partition constraints require the actual masks. The [sharp width theorems](permutations#sharp-widths-for-one-independent-edge-layer) show that with a single common layer modulo row and column effects, two rows permit $2(n-2)!$ distinct columns and three rows permit $3(n-3)!$ on $n\ge4$ letters.

## How much larger can the number of row profiles be?

At a three-colouring cut with $a$ left and $b$ right vertices, each chosen column permits a short local code for the rows meeting it. The representative theorem supplies a cover by at most rank many columns. This bounds the number of distinct nonzero rows by rank times $\min(2^a,3^b)$ over every field.

The [balanced-cut construction](profiles) and its [weighted extension](profiles/lifts) give the other direction. For every $1\le c<(3/2)^{57/92}$ and all sufficiently large $n$, there is an $n$-vertex graph with at least $c^n$ distinct nonzero rows per unit of rank over all fields simultaneously. A 20-vertex computational example already gives a ratio of at least $105.68$. The optimal exponential base is unknown. The [forest criterion](profiles/forests) determines when the private-leaf construction reaches full binary rank and full ordered width. The [list recovery theorem](profiles/recovery) classifies when this family keeps all $3^N$ row distinctions. A [strict gap](profiles/gap) separates the best attainable ratio under this condition from the ratio achievable with the same exponential row growth.

## A common order over every field

For the three-colouring relation of the Heawood graph, the [least possible peak prefix rank](../cut-spectra#the-heawood-optimum-over-every-field) is 96 in characteristic 2, 99 in characteristic 3, 102 in characteristic 5, and 105 otherwise. A single order works in every field. The lower proof uses 18 triangular patterns of size 105 and an exceptional matrix with two complementary certificates. The same [guide](../cut-spectra) gives the zero result for all Grötzsch cuts.

## The sharp support rank and the rate of independent repetition

**The minimum rank over all fields and all matrices with this support is 21.** The unweighted integer calculation gave 24 as the best upper bound from reducing that matrix modulo a prime. We can close the gap by keeping the zero pattern and changing the nonzero coefficients. Rank below 21 is impossible by the triangular certificate.

### Where the weights come from

Identify the colours with $\mathbb Z/3$. For each proper cycle colouring, put its singleton first. The outer word is then a relabelling of $20101$ and the inner word a relabelling of $20011$. Record the singleton position $i$ and write the relabelling as $t\mapsto x+st$ where $s=\pm1$. The row $(i,x,s)$ sees exactly the following columns, with arithmetic modulo 5 and 3 in the first two positions.

| Column | Weight in $\mathbb F_4$ |
|---|---|
| $(i+1,x-s,s)$ | $1$ |
| $(i+2,x-s,-s)$ | $1$ |
| $(i-2,x,-s)$ | $a_s$ |
| $(i-1,x+s,s)$ | $a_s$ |

Take $\omega^2=\omega+1$, $a_+=\omega^2$, $a_-=\omega$. [The independent check](four.py) compares the formula with the actual compatibility test on every entry.

Here is a short way to see the cancellation behind this choice. Extend to $\mathbb F_{16}$ and act on functions of the form $z^i u^x b_s$, where $z^5=u^3=1$. Both orders are odd, so the 15 characters give a basis on the two cyclic coordinates by the Vandermonde determinant. The two orientations give the matrix

$$
\begin{pmatrix}
zu^{-1}+\omega^2 z^{-1}u & z^2u^{-1}+\omega^2 z^{-2}\\
z^2u+\omega z^{-2} & zu+\omega z^{-1}u^{-1}
\end{pmatrix}.
$$

Its determinant is $z+z^{-1}+z^2+z^{-2}+u+u^{-1}$. The first four terms sum to the indicator of $z\ne1$, the last two to the indicator of $u\ne1$. In characteristic two their sum vanishes in $1+4\cdot2=9$ blocks. Each such block has rank one. At $(1,1)$ the top left entry is $\omega$, and when $z\ne1$ its vanishing would make $z^2$ both a fifth and a third root of unity. The six remaining blocks have full rank. Thus the rank is $9+2\cdot6=21$, unchanged by field extension.

[The Lean certificate](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpokeFitCertificate.lean) checks a rectangular product through 21 coordinates over [four explicit scalars](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpokeFitQuad.lean). It checks every zero and nonzero directly against the two cycle colourings. [The lower bound](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpokeFitRank.lean) applies over any field. These arguments are independent of the character calculation. A separate binary expansion using two-by-two multiplication matrices gives rank 42, as expected by restriction of scalars. Assigning weight one everywhere on the support gives rank 26 over the very same four-element field.

### Every tensor power

[The general rate theorem](rates) proves that unpriced and ordered-price representative counts have the same exponential rate for every independent repeated relation on a finite witness alphabet. It also bounds the effect of continuation-dependent changes of order and gives sharp separating examples. [Continuation-dependent additive prices](rates#costs-that-depend-on-the-continuation) have a common rate with the tropical rank of the cost table under independent repetition. [History-dependent row charges](rates#how-accurately-must-a-shared-charge-be-known) preserve this rate when their values fit in subexponentially many unit intervals.

Let $U_d$ denote the worst minimum representative size over all offers for $d$ independent copies, with prices tied. The [finite theorem](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpokeFitExact.lean) gives

$$
U_d\le 21^d\le (4d+1)U_d.
$$

With ordered prices the worst size is **exactly** $21^d$, attained using at most $4d+1$ levels. Tensor the two rectangular factors to get the upper bound. For the lower bound, take words in the 21 diagonal labels. Charge the sum of their levels from the five-level certificate. If a word is accepted by another word's private continuation, its level in each changed coordinate must increase strictly. Thus a replacement of no greater total price must be identical. Taking a largest equal-sum class yields the unpriced estimate. [The general product lemma](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpokeFitPower.lean) works with any ordered block certificate. [The limit proof](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpokeFitLimit.lean) gives $\lim_{d\to\infty} U_d^{1/d}=21$.

This specializes the induced-matching rate of [Groenland et al., §§3 and 7](https://arxiv.org/abs/2312.03859). Their Lemma 7.1 takes words of a fixed balanced composition. Grouping by total level here gives a bound for every length. With one level per diagonal entry this estimate has denominator $20d+1$. Reusing levels changes it to $4d+1$. The [Helly capacity manuscript, Theorem 1.1](https://hexagonmath.org/pdf/2612.04737v1) treats the largest inclusion-minimal cover of a prescribed relation via a reduction of neighbourhoods. Here the adversary chooses the offer and the compressor minimizes the size of its representative. Changing the offer constraint or allowing the cut to move can change the problem.

[Arbitrary positive leaf multiplicities](profiles/marks) realize the partition theorem by pinning colours at the vertices with at least two leaves. This yields exact criteria for full row count and full binary rank. A mark in every component makes rank over every field and the width at every fixed ordered price assignment equal the number of proper right words. With full row count, the [sharp bound](profiles/marks#the-sharp-growth-constant-with-full-row-count) is $D^3\le2^n W_0^3$, with equality exactly for unions of two-leaf stars. The [exact maximum at each size](profiles/marks/maximum) for rank in this class follows from a certificate using just two prices.

## Petersen verification

Use the [spoke cut](../cut-spectra) of the Petersen graph. Rows are proper three-colourings of the five-cycle and columns are proper three-colourings of the step-two cycle on the same indices. The spoke test requires pointwise inequality. Each side has 30 rows or columns, ordered lexicographically as five digits in $\{0,1,2\}$. Every row has four ones.

[Petersen](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/Petersen.lean) certifies both enumerations by inverse maps. [PetersenLower](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PetersenLower.lean) checks ordered certificates for 12, 18, 20 and 21 rows directly on five-digit colourings. [PetersenFull](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PetersenFull.lean) proves that all these pattern questions and the field rank are unchanged when we put back the improper half-assignments, giving a 243 by 243 matrix. The exact counts of subsets in the table come from the enumerations below.

There are two different rank questions. For the **zero-one matrix**, [PetersenSmith](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PetersenSmith.lean) verifies four matrix products over the integers. With $A$ the cut matrix and $D$ diagonal, these are $UP=I$, $VQ=I$, $UA=B$ and $BV=D$. They certify unimodular equivalence. Naming $B$ keeps the work cubic. The list of diagonal entries, in divisibility order, is 24 ones, two fives, a ten and three zeros. [PetersenRank](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PetersenRank.lean) changes scalars to give rank 24 in characteristic five, 26 in characteristic two and 27 over all other fields. For the **support**, replacing ones by arbitrary nonzero coefficients can reduce rank further. Every triangular pattern still gives a nonsingular minor.

[The table generator](spoke_tables.py) packs colourings, inverse maps and diagonal certificates into natural numbers. [The integral generator](smith.py) updates a matrix, the two transformations and both inverses by elementary operations. Neither generator is trusted by Lean. The checkers read the resulting digits with integer division and remainder and use kernel reduction for the finite equalities.

### How the upper certificates work

[PeelSpectrum](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PeelSpectrum.lean) gives an equivalence for all sizes and level counts on the full $243\times243$ matrix. For $k>0$ the displayed maximum bounds the number needed on every menu with $k$ allowed prices. There is also one price assignment and a menu of exactly that size from which no row can be deleted.

The proof shares three tests. A menu of size at least 13 must leave a row after one round. The thresholds for two and four rounds are 19 and 21. Three rounds inherit the four-round upper bound. The weighted rank obstruction handles all larger numbers of levels.

1. A nonempty menu which eventually peels has an exposed edge. [Relabelling](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PeelSymmetry.lean) preserves an upper bound on the number of rounds. [Four generators](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PeelAlignment.lean) move the exposed column to zero by decreasing a finite distance. A reflection fixing that column leaves two possible owners.
2. Exactly one of those two owners is present and the other two neighbours of column zero are absent. The 26 other rows are free. [The encoder](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PeelSpokes.lean) uses 27 bits, including the choice of owner. This reduces $2^{30}$ arbitrary masks to $2^{27}$ tests, with no claim that the tests are orbit representatives.
3. [The generic checker](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PeelCertificate.lean) stores a truth table for each row. Each step retains a bit only if the previous bit was set and each incident column has a surviving rival. It suffices to check a subset of the rivals, since this can only undercount survivors. The [packed arithmetic](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PeelTable.lean) shares the threshold computation across all three tests. Each bit position implements one complete assignment.
4. [The kernel calculation](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PeelBatches.lean) verifies 32 sections of $2^{22}$ assignments each. It uses ordinary natural-number reduction. The [table generator](peel_tables.py) is reproducibility material. Lean checks the generator actions, rival data and assignment coverage directly against the graph.

### Independent enumerations

[The histogram](peel.csv) records the exact number of rounds for every subset size. A value of $-1$ means a nonempty stopping set remains. For every finite entry the last field gives one subset mask, with bit zero for the first row. [The certificate reader](petersen.py) checks examples directly against the original relation and prints ordered diagonal entries for the four strict increases.

* [Orbit enumeration](peel.cpp) constructs the two cycles separately. Index rotations and reflections paired with colour permutations preserve the two relations and every peeling round. The program checks incidence preservation, scans for least subset masks, weights by orbit size using the stabilizer, and counts 17,916,496 orbits covering $2^{30}$ subsets.
* [Independent enumeration](check_peel.cpp) starts from the [full colouring list](../cut-spectra/cut_spectra.py). As the subset mask increases it maintains the unique owners of columns. Deleting all exposed rows gives a smaller mask whose depth is already known, or a nonempty fixed point. The program visits every subset without symmetry reduction. Both enumerations give the same 145 nonempty bins. Agreement and the small controls are independent checks of the finite implementation.

From this directory, with Python 3.10 or later, GCC or Clang, and assertions enabled, run

```sh
python3 -B controls.py
python3 -B reports.py
python3 -B valuations.py
python3 -B columns.py
python3 -B changing.py
python3 -B petersen.py
python3 -B peel_tables.py
python3 -B spoke_tables.py
python3 -B smith.py
python3 -B smith.py --lean
python3 -B four.py
python3 -B four.py --lean
c++ -O3 -std=c++17 -Wall -Wextra -pedantic peel.cpp -o peel
./peel | diff -u peel.csv -
c++ -O3 -std=c++17 -Wall -Wextra -pedantic check_peel.cpp -o check_peel
python3 -B petersen.py --supports | ./check_peel > independent.csv
cut -d, -f1-3 peel.csv | diff -u independent.csv -
```

[Small controls](controls.py) compare direct threshold reports and explicit subset minimization against private continuations. They cover every three-by-three support with three ordered static prices, and every two-by-two support with prices depending on both indices in the four-element Boolean lattice.

## Lean verification

[The core audit](../../PricedAudit.lean) lists 72 theorems. [The transport audit](../../BudgetTransportAudit.lean) lists 51 more. See also the [valuation audit](../../WitnessValuationAudit.lean) and [column audit](../../ColumnPartitionAudit.lean). [The Petersen audit](../../PetersenAudit.lean) names 40 results and [the support audit](../../SpokeFitAudit.lean) names 35. [The changing-cut audit](../../DynamicCoverAudit.lean) adds 71. [The row profile audit](../../ProfileAudit.lean) lists 121. [The peeling audit](../../PeelAudit.lean) adds 43. [The colouring cut audit](../../ColourCutAudit.lean) adds 67. The [Laurent](../../LaurentAudit.lean) and [ratio](../../RatioClassesAudit.lean) audits cover another 58 and 7 respectively. The [monomial rank audit](../../MonicAudit.lean) adds 21. The [four-column audit](../../QuarticAudit.lean) adds 37. The [edge layer audit](../../EdgeLayerAudit.lean) adds 47. The [cube variation](../../CubeVariationAudit.lean) and [substitution](../../WeightMinorAudit.lean) audits add 30 and 56. The [network audit](../../SwitchCutAudit.lean) adds 76. The [prefix audit](../../PrefixRankAudit.lean) adds 56. Related [symmetric](../../PowerElementaryAudit.lean), [integral](../../IntegralWidthAudit.lean), [Bézout](../../BezoutWidthAudit.lean) and [three-block](../../CutGapAudit.lean) audits add 62, 27, 19 and 41. The [central letter](../../CentralTraceAudit.lean) and [factorization](../../VertexFactorAudit.lean) audits add 73 and 18. The [shared-constant audits](advice#verification) add 25, 24 and 15. The [batch and cover audits](rounds#verification) add 57 and 27. The [chain and negation audits](rounds/negations#verification) add 16 and 33. The [rounding and chain audits](rounds/balanced#verification) add 19 and 24. The [lexicographic product and persistence audits](rounds/persistent#verification) add 28 and 44. The [primitive cofactor audits](laurent/laminar#verification) add 49, 23, 28 and 44. The [equality audits](laurent/laminar/equality#verification) add 19, 23 and 36. The [column basis audits](laurent/laminar/bases#verification) add 44, 22 and 12. The [simultaneous equality audits](laurent/laminar/bases/exchange#verification) add 14, 28 and 12. The [field and cofactor audits](laurent/laminar/equality#verification) add 16, 17, 10 and 18. The [colour comparison and decay audits](profiles/mixing#verification) add 37 and 28. The [walk and lift audits](profiles/lifts#verification) add 30 and 34. The [exposure, binary cube and forest audits](profiles/forests#verification) add 27 each. The [list recovery audits](profiles/recovery#verification) add 33, 36, 24 and 20. The [cycle volume and growth audits](profiles/gap#verification) add 27 and 26. The [tag and price audits](tags#verification) add 48 and 13. The [marked list and table audits](profiles/marks#verification) add 41, 17, 41 and 38. The [cycle and extremal audits](profiles/marks#verification) add 25 and 22. The [two-price and size audits](profiles/marks/maximum#verification) add 33 and 29. The [local test, cone and sign audits](cubics#verification) add 72, 13 and 29. The [Schur product audit](cubics/five#verification) adds 38. The [restriction, square and general position audits](cubics/five#verification) add 60, 13 and 21. The [pairing and merge audits](cubics/five#verification) add 36 and 33. The [letter, shape and nine-position audits](cubics/five#verification) add 37, 30 and 26. The [circuit, repetition and triple audits](cubics/five#verification) add 31, 21 and 13. The [double, five-factor, normalization, entry and sign audits](cubics/five#verification) add 23, 11, 14, 6 and 15. The [repetition audit](rates#verification-of-the-order-bounds) adds 31. The [assignment and capacity audits](rates#prior-work-and-checks) add 11, 35 and 10. The [resolution audit](rates#how-accurately-must-a-shared-charge-be-known) adds 25. [The combined check](audit.py) adds these to the [construction index](../construction). Run from the Lean project directory with its pinned dependencies.

```sh
index=../../tools/witness-rigidity/compatible/priced/audit.py
lake build $(python3 -B "$index" --targets)
lake env python3 -B "$index"
lake env python3 -B ../../tools/witness-rigidity/replay.py PricedAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py BudgetTransportAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py WitnessValuationAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py ColumnPartitionAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py PetersenAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py SpokeFitAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py DynamicCoverAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py ProfileAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py PeelAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py ColourCutAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py LaurentAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py RatioClassesAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py MonicAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py QuarticAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py EdgeLayerAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py CubeVariationAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py WeightMinorAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py SwitchCutAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py PrefixRankAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/replay_paths.py
lake env lean ../../tools/witness-rigidity/AllAxioms.lean
```
