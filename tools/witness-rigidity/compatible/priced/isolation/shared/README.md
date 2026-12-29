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
