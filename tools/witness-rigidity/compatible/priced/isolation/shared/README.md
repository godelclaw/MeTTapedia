# The cost of reusing information across witness tests

A fixed input $x$ supplies bits indexed by $I$. A test $R(x,y)$ tells whether point $y$ is a witness. A successful filter has exactly one such point. Consider a cut $U\subseteq I$. Write $x|z$ for the input taking $U$ from $x$ and all other coordinates from $z$.

## What a message certifies

A view of a predicate $P$ on a domain $A$ assigns one of $w$ labels to each $x\in A$. Whenever $x,z\in A$ get the same label, $P(x|z)$ must equal $P(z)$. The hybrid $x|z$ need not be in $A$. In particular, a one-way message computing $P$ on all inputs is a view. So is an interactive transcript whose class is a monochromatic rectangle. For $A=P$ even a cover by positive rectangles suffices, by choosing any covering rectangle for each input.

A fooling set consists of positives such that for any two distinct members at least one of the two hybrids is negative. Its size bounds the number of labels from below. For independent sets a crossing matching of size $t$ **induced in the whole graph** gives $2^t$ positives. Choose one endpoint of each edge and set all other bits to zero. A disagreement produces the two ends of some edge in one of the hybrids.

Suppose every successful index decodes whether the input is independent. The view sizes $w_y$ below need only work on independent inputs, with the exchange condition still tested on the hybrids.

- If $d$ is always a solution and is alone on independent inputs, every filter $F$ containing $d$ satisfies
  $$
  2^t \le \prod_{y\in F\setminus\{d\}} w_y .
  $$
  The messages certify that all other tests in this filter still reject. Hence the filter still isolates $d$ and forces a positive answer.
- Without any common witness, assume every independent input has a successful filter. If $\mathcal J$ indexes the filters decoded positive then
  $$
  2^t \le \sum_{j\in\mathcal J} \prod_{y\in F_j} w_y .
  $$
  Record one such index and its entire tuple of messages. Even when the isolated witnesses differ, the hybrid reproduces the outcomes of the second input on the chosen filter.

The second argument is a union of certificates. The same proof works whenever a test set chosen for each positive input suffices to force positivity by agreement on that set. The test sets can overlap arbitrarily.

## Shared computation

Let one message of $a$ bits serve every test. Each test can additionally send $w$ bits. Equal common messages and equal messages for one test must guarantee exchange for that test. The common message can depend on the entire input. For one determining set of $r$ tests the cost is at most $a+wr$ bits. If different positives use different sufficient sets $F_j$, the label count is at most
$$
2^a\sum_j 2^{w|F_j|}.
$$
A branch identifier is included in this sum. The common message is paid once per cut. On a matching across a single cut the underlying communication bound is tight. Send $a$ endpoint values once, then the remaining left endpoints in blocks of $w$ and check each block against its right partners. This statement concerns the communication interface, without a formula-size condition.

## Why some cut is costly

Fix the [locally sparse graphs](../percent/README.md) with $v$ vertices, degree at most 100, local scale $s>0$ and at least $99.98v$ directed arcs. They have at most $3|S|$ directed internal arcs on each set of size at most $10101s$. Their directed arcs are covered by 40,401 induced matching classes.

Take any family of cuts containing $I$ in which each nonsingleton can be covered by two strictly smaller members. Overlap is permitted. Some member crosses a whole-graph induced matching of more than $6s$ edges.

1. Choose $T$ maximizing internal directed arcs minus $99|T|$. The optimum is positive, so $|T|>10101s$. Comparing with $T\setminus S$ shows that each $S\subseteq T$ of size at most $10101s$ sends at least $48|S|$ edges to $T\setminus S$.
2. Choose a smallest member meeting $T$ in more than $10101s$ vertices. One of its two smaller covering members meets $T$ in more than half that threshold and at most the threshold.
3. Its cut carries more than $242424s$ outgoing arcs. One matching class supplies more than $6s$ of them.

Thus if the interface is available on every member of one such family, $a+wr>6s$ in the single-certificate case. With varying certificates, $a+b>6s$ whenever the sum above without $2^a$ is at most $2^b$. On the resistant graphs $s$ grows linearly with $v$. A common cut family matters. A matching can have a large cut when partners are separated and a tree with only one crossing edge per cut when partners are grouped. An unrestricted circuit can test all edges in linear size on bounded-degree graphs.

The matching condition is the cut measure used in [sim-width](https://arxiv.org/abs/1606.08087). Related applications of matchings and rectangles to branching programs and graph CNFs include [Razgon's partial matching width](https://arxiv.org/abs/1709.08890) and [Capelli's work on graph CNFs](https://chercheurs.lille.inria.fr/~fcapelli/publi/these_capelli.pdf#page=173). Here the quantitative conclusion concerns the costs of shared information, local witness tests and the choice of a sufficient filter.

## Proof map

[WitnessCutView](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutView.lean), [WitnessCutCompose](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutCompose.lean) and [WitnessCutAnchor](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutAnchor.lean) establish the exchange law, arbitrary unions, products and isolation. [WitnessCutMatching](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutMatching.lean) proves the fooling-set bound. [WitnessCutCore](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutCore.lean), [WitnessCutSplits](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutSplits.lean) and [WitnessCutLoad](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutLoad.lean) give the common cut. [WitnessCutAssembly](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutAssembly.lean) builds a splitting family from overlapping supports. [WitnessCutShared](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutShared.lean) and [WitnessCutBudget](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutBudget.lean) prove the additive shared-message bounds.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.WitnessCutBudget
lake env python3 -B ../../tools/witness-rigidity/replay.py WitnessCutBudgetAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/shared/cuts.py
~~~

The control checks 865 pairs of fooling inputs, 84,035 filter lists with 2,718 valid decoders and 1,126,248 evaluations of the matching messages. In 2,625 valid cases the common-anchor premise fails. It also checks a crossing matching invalidated by an internal edge.

## Boolean formulas with repeated variables

Use any fixed formula tree built from AND, OR and NOT, with assignment atoms $y_i$, Boolean constants and input bits $x_i$ as leaves. Only the values of the input leaves vary with $x$. At each subtree count the **distinct input variables with occurrences both inside and outside**. Write $a$ for the maximum over subtrees.

For a fixed witness, send the subtree value. Also send the $a$ shared input bits, once for all witnesses. The hybrid on the subtree's variables reproduces its value from the first input and all outside data from the second. It therefore agrees with the second input whenever the messages agree. Subtree supports form a splitting family after adjoining cuts for omitted variables. Supports can overlap, and equal parent and child supports can be collapsed.

On the same graphs, with a common witness $d$ alone on independent inputs, every filter containing $d$ must satisfy
$$
a+(|F|-1)>6s.
$$
This holds for every successful-index decoder that is correct on the whole input cube. With no common witness but a successful filter on every independent input, $a+b>6s$ when $\sum_j2^{|F_j|}\le 2^b$. In particular the first bound needs no closure hypothesis on the supports of the witnesses. It applies to the actual packed prefix description when only fixed payloads for these parameters vary. Arbitrary changes of the parse tree with the input are outside this model.

The maximum shared count is at most the number of distinct input variables appearing more than once. The gap can be large. For the disjunction of $x_i\land x_i$ over $v$ variables the counts are $1$ and $v$. Omitting the shared bits altogether is unsound. A subtree $x_0\land x_1$ can have equal output on two inputs even when its context observes different values of another occurrence of $x_0$.

There is a matching obstruction in order of growth for the length of the list in the read-once case. Suppose $K\ge L=8(n+2)(B+1)$, where $n$ counts assignment bits and $B$ bounds the physical description length. If $2^n\le(K-L)m$, take a partition into $K-L$ parts of size at most $m$ and append $L$ filters for validity. This one list forces $a+(m-1)>6s$ for **every** common-witness encoding above, even when designed after seeing the list. In particular with $a=0$, $m=6s+1$ suffices to rule out the encoding. Together with the [positive bound using edge names](../blocks/README.md#exact-threshold-in-physical-prefix-formulas), both counts of required assignments per filter are linear in $v$ when $v$ is at most a fixed multiple of $s$. This is a limitation on a reduction. The list alone gives no upper bound for selection.

[WitnessCutScope](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutScope.lean) and [WitnessCutBoundary](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutBoundary.lean) follow the context through each connective. [WitnessCutCopies](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutCopies.lean) relates the boundary to repeated variables. [WitnessCutScheme](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutScheme.lean) specializes the information inequalities and [WitnessCutBarrier](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutBarrier.lean) constructs the valid obstructing list.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.WitnessCutBarrier
lake env python3 -B ../../tools/witness-rigidity/replay.py WitnessCutBarrierAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/shared/formulas.py
~~~

The control checks 559,598 exchanges on 160 trees. The maximum boundary is strictly smaller than the global repeated count on 38 trees. The separate family with one shared bit is checked through 64 variables.
