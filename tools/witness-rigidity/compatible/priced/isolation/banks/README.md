# Selection with many possible answers at zero

Let $v$ be the number of source bits and $m=\lfloor\log_2 v\rfloor$. For each positive integer $j$ and all sufficiently large even $v$, [the upper bound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankUpper.lean) gives one family of satisfiable ordinary formulas and a fixed list with the following simultaneous guarantees.

| Quantity | Bound |
|---|---|
| Physical bit probes, nonadaptive | $1024\cdot 4^j$ |
| Probability of an incorrect answer, on each input | $\le 1/4$ |
| Indices successful on the zero input | $K=4\lfloor8\cdot 2^m/m\rfloor\le32v/m$ |
| Assignment bits | $\le17+(2+8/j)m$ |
| Total list length for $b$ assignment bits | $K+2^b$ |

For fixed $j$ this is a constant probe bound, with polynomially many assignment names. The exponent in the size of the assignment universe approaches two as $j$ increases. For example $j=1$ permits 4,096 probes. The formulas have a polynomial size lookup table with one occurrence of each varying input bit. The selector can use unlimited local computation. All probabilities use uniform finite choices.

The list isolates every nonempty subset of the assignment universe. The probe guarantee applies to descriptions in the constructed family. Fix a bipartite graph of maximum degree 100 with at least $99v$ directed arcs, counting both directions. Each input $x$ marks vertices. Independent inputs have only a common dummy witness. Each successful answer there must contain the dummy. Whenever more than $3v/8$ undirected edges are marked at both ends, **no** answer containing the dummy succeeds. The selector must also succeed with the stated probability on every intermediate input.

## A simultaneous test for all input words

Let $D(x)$ be the set of directed arcs with both endpoints marked. For any nonempty finite universe and a family of at most $2^v$ subsets, build a table with $K$ columns and
$$
L=8\cdot 2^m\cdot256^h,\qquad h=\lfloor m/j\rfloor+1
$$
entries per column. Each entry is an ordered $h$-tuple of universe elements. A column rejects a subset $D$ if at least one entry lies entirely in $D$.

1. If $D$ has density at least $1/256$, every column must reject it.
2. If its density is at most $1/(256\cdot4^j)$, fewer than $K/4$ columns may reject it.

These demands can hold simultaneously. Draw all tuple coordinates independently. For a dense set one batch of $256^h$ entries misses with probability at most $1/2$. So one column misses with probability at most $2^{-8\cdot 2^m}$. For a sparse set a column rejects with probability at most $8\cdot2^m/4^{jh}\le 2^{3-m}$. Put $g=K/4$. The probability that $g$ columns reject is at most $2^{4g+(3-m)g}$ by a union over subsets. For $m\ge14$, $(m-7)g\ge3\cdot2^m$. Both tails, including all choices of columns, are each at most $2^{-3\cdot2^m}$ per input. The union over all inputs has probability strictly below one.

This is related to the randomized AND–OR–AND construction for promise majority, discussed by [Cook, FSTTCS 2020](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2020.19). Here the number of rejecting middle gates matters even when the top AND outputs zero. The [finite existence theorem](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankExistence.lean) counts functions with integer arithmetic. The table can be fixed nonuniformly.

## Reading an answer

Use distinct witness names for the dummy, each arc and each tuple occurrence. Repeated tuples keep distinct names. An arc or tuple name is accepted when all its endpoints are marked. The dummy always qualifies. Unassigned names never qualify. Thus each nonempty fiber of the witness relation is a conjunction of positive input literals. One filter per column contains the dummy and all its tuple names. Add one singleton per non-dummy assignment, with an empty filter in the dummy slot.

Sample $2\cdot256\cdot4^j$ uniform arcs with replacement. On the first marked arc return its singleton. Otherwise return an independently uniform column. A singleton hit succeeds. The exact error probability is
$$
\frac{\#\{\text{rejecting columns}\}}{K}
\left(1-\frac{|D(x)|}{|\text{arcs}|}\right)^{2\cdot256\cdot4^j}.
$$
At low density the first factor is at most $1/4$. Above that threshold the second is at most $1/4$. The test uses at most two physical bit addresses per sampled arc, with duplicate addresses coalesced. The formula can implement each vertex requirement by a disjunction of equality tests on the witness, with the input bit appearing only in the final guard. See also the [one-column comparison](../sampling/README.md) with $v$ assignment bits.

## Proof map and controls

* [SelectiveBankCount](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankCount.lean) and [SelectiveBankCluster](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankCluster.lean) give the finite product and subset bounds. [SelectiveBankColumns](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankColumns.lean), [SelectiveBankScale](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankScale.lean) and [SelectiveBankExistence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankExistence.lean) prove the simultaneous test.
* [SelectiveBankNames](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankNames.lean), [SelectiveBankFilters](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankFilters.lean), [SelectiveBankSample](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankSample.lean) and [SelectiveBankError](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankError.lean) prove the exact-one and probability claims.
* [SelectiveBankInterface](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankInterface.lean) specifies the common witness and gap. [SelectiveBankFormula](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankFormula.lean) and [SelectiveBankPhysical](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankPhysical.lean) realize the semantics and cost. [SelectiveBankDimension](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankDimension.lean) and [SelectiveBankUpper](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankUpper.lean) give the parameters and graph supply.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankUpper
lake env python3 -B ../../tools/witness-rigidity/replay.py SelectiveBankUpperAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/banks/check.py
~~~

The independent control uses the seven perfect matchings obtained by translating the three-bit cube by a nonzero vector. Each column rejects all sets of size five or larger, while at most one column rejects any set of size two. It checks all 256 sets and 917,504 three-sample trials, with 63,448 incorrect answers. At the boundary, 70 four-element sets escape at least one column. The separate integer checks test 14,960 parameter combinations.

## Lower bounds with a fixed filter list

We use the same graph and gap as above. Write $M=|W|$ for the size of the assignment universe. Each witness $w$ has a **fiber** consisting of the inputs $x$ on which $w$ is a solution. Suppose every fiber is empty or a subcube, given by a conjunction of arbitrary signed input literals. The dummy $d$ is always a solution and is unique at zero. Any successful index containing $d$ certifies at most $3v/8$ conflicting undirected edges. Only this direction of the promise is needed for the lower bound. See [SelectiveBankInterface](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankInterface.lean).

Allow arbitrary local computation, adaptive probes, and a finite random seed with arbitrary real probabilities independent of the input. Require error at most $1/3$ at every input. **Only the expected number of distinct probed sites at zero is charged.** For fixed $t\ge1$ bounding that expectation, [SelectiveBankWitnessCount](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankWitnessCount.lean) proves, uniformly in the graph and list,
$$
\liminf_{v\to\infty}\frac{\log M}{\log v}
\ \ge\ 2+\frac{\log(3/2)}{\log(32t)}.
$$
The Lean formulation gives the eventual bound for every strictly smaller exponent. There is no size hypothesis on the index set, even finiteness is unnecessary for this result. The assignment universe is finite.

For $t=1024\cdot4^j$ the excess over two is bounded below by $\log(3/2)/\log(32t)$ and the construction gives at most $8/j$ in the limit. The dependence of the excess on the probe budget is therefore of order $1/\log t$ for large fixed $t$. The constants are still separated. At $j=8$ the lower and upper excesses are about $0.01887$ and $1$. These bounds concern the required witness universe, even when the selector can compute without restriction between probes.

### From random paths to one deterministic circuit

Run the selector on the blank word. Record the set $U$ of inspected sites and the answer $a$. If another input vanishes on $U$, exactly the same run is possible with that seed. Thus the probability that it vanishes on $U$ **and** $a$ fails there is at most $1/3$. This is the entire observation hypothesis in [SelectiveBankExposure](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankExposure.lean). [SelectiveBankPath](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankPath.lean) derives it for adaptive trees on physical bit wirings, including aliases and fixed bits. [SelectiveBankBridge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankBridge.lean) gives the same interface directly for the preceding construction.

Mute to zero every site inspected with probability greater than $8t/v$. At most $v/8$ sites are muted. On an input with at most $\varepsilon v$ ones the chance of encountering any remaining one is at most $8t\varepsilon$. In particular for $\varepsilon=1/(48t)$, an answer successful at zero and on the muted input has probability at least $1-1/3-1/3-1/6=1/6$. By independent sampling, $4(v+1)$ blank answers suffice simultaneously on all such words, since $2^v(5/6)^{4(v+1)}<1$. Discard the answers unsuccessful at zero. The surviving indices all contain $d$. See [SelectiveBankCoupled](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankCoupled.lean), [SelectiveBankSubfamily](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankSubfamily.lean) and [SelectiveBankBlank](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankBlank.lean).

For each retained index form the DNF of the non-dummy fibers it contains, restricted by the muting. This DNF tests failure of that index. There are at most $M$ shared terms. AND the DNFs together.

* If the original word has at most $\varepsilon v$ ones, some index succeeds after muting, so the circuit rejects.
* If the original word has at most $v/3$ zeros, after muting at most $(1/3+1/8)v$ zeros remain. But a word with at most $3v/8$ conflicts has at least $393v/800$ zeros by the [partial cover inequality](../sampling/README.md). Every retained index fails. The circuit accepts.

[SelectiveBankCompile](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankCompile.lean), [SelectiveBankRejection](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankRejection.lean) and [SelectiveBankReduction](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankReduction.lean) prove the reduction. Apply the asymmetric [promise majority theorem](../majority/README.md) with $x=1/(48t)$ and $y=2/3$. The $O(v)$ middle gates are absorbed by the superquadratic lower bound. This use of asymmetry is important. Replacing the high threshold by $1-\varepsilon$ would give a weaker dependence on $t$.

### How many answers at zero?

A second bound is finite. For any set of $k$ indices successful at zero, let $p$ be the probability the blank run returns one of those indices. [SelectiveBankConcentration](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankConcentration.lean) proves for $k>0$
$$
p\le \frac13+\frac{8t k\log(1+4M/k)}{v\log(4/3)}.
$$
In particular, for polynomial $M$, any set of $o(v/\log v)$ successful answers carries mass at most $1/3+o(1)$. Counting all successful answers gives $k=\Omega_t(v/\log v)$ for each fixed polynomial bound on $M$. The construction realizes that order. [SelectiveBankTradeoff](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankTradeoff.lean) also gives the direct strict bound $v\log(4/3)/(48t)<k\log(1+4M/k)$ for the full set in a finite list.

Here is the extra circuit ingredient. In an AND of at most $k$ DNFs solving the promise with thresholds $\varepsilon,\eta$, fix sites to zero independently with probability $0<\alpha<\eta$. Set $a=1/(1-\alpha)$ and $c=\eta/(\eta-\alpha)$. Price each live term by $a^w$ for remaining positive width $w$. The expected bill is at most $M$. Minimize $\eta v$ times the bill plus $cM$ times the number of zeros over the support. Its expectation is at most $cM\eta v$. Thus the zeros number at most $\eta v$ and the bill at most $cM$.

At the all-ones completion choose one true term per DNF and deduplicate. Keeping only their positive sites at one still accepts. Their widths sum to more than $\varepsilon v$. Pad with zeros up to $k$ and use concavity of log to get
$$
\varepsilon v\log a < k\log(1+cM/k).
$$
[PromiseDepthZeroPins](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthZeroPins.lean), [PromiseDepthCertificate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthCertificate.lean), [PromiseDepthPadding](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthPadding.lean) and [PromiseDepthFanIn](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthFanIn.lean) verify this argument. For a chosen set of answers with mass $p>1/3+8t\varepsilon$, the same reduction works with that set alone. Taking $\alpha=1/4,\eta=1/3$ and $\varepsilon=k\log(1+4M/k)/(v\log(4/3))$ would contradict the strict inequality. This proves the claimed probability bound.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankBridge
lake env python3 -B ../../tools/witness-rigidity/replay.py SelectiveBankBridgeAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/banks/mass.py
~~~

The control checks 10,240 adaptive path pairs and 248,832 signed restrictions. It tests certificate compression in 1,260 small shared circuits, including 2,076 cases where a repeated use can be removed from a particular accepting certificate.
