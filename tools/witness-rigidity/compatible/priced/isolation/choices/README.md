# Choosing filters across independent repetitions

A menu consists of several lists, indexed by $c$, on the same set $Z$ of filter labels. Assume every promised input has **exactly one successful label per list**. Each list therefore partitions the inputs. Write $w_c(z)$ for the number of inputs assigned to label $z$. A second condition, **full crossing**, means that every tuple of labels, one for each list, occurs on at least one input.

Given an output word $z\in Z^n$, a mask $M(z)_i$ chooses the list supplying the filter at coordinate $i$ of that column. The solution set and the resulting filter both factor over the coordinates. The choice of list may depend on the entire proposed output word. Validity means every input word has a successful column.

## When a fixed choice is optimal

**Validity.** Under full crossing a mask gives a valid list precisely when it is [separated](../masks/README.md#the-classification). Every pair of distinct words must differ somewhere that uses the same list. In that case every input word has exactly one successful column, and the column loads are
$$
L_M(z)=\prod_i w_{M(z)_i}(z_i).
$$
Indeed, the input supplies a pool of labels at each site. A successful column is exactly a splice of these pools. Full crossing lets us test all possible pools. See [ServiceSplice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceSplice.lean) and [ServiceAdaptive](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceAdaptive.lean).

**Optimality.** Suppose some option $b$ is least in majorization, meaning that for each $c$ a doubly stochastic matrix sends $w_c$ to $w_b$. Choosing $b$ at every site minimizes the number of unserved requests **simultaneously at every capacity**, even among valid masks with cyclic dependencies. Apply the [two-mask theorem](../masks/README.md#adaptive-choice-and-majorization) with a constant output choice. [ServicePartitions](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServicePartitions.lean) identifies the unique-label loads with the price profile, so the exact number unserved at integral capacity $k$ is $\sum_z(L_M(z)-k)_+$. The proof in [ServiceAdaptive](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceAdaptive.lean) also compares the rational deficiency curves.

This concerns assigning distinct requests to slots at each label. There is no assumption about the time to find the successful column of a given input.

## When no option is least

Take 27 rows, each with a single solution. Each column contains exactly the solutions of its assigned rows. Use the following counts of rows with a given pair of labels, first list $A$ along the rows and second list $B$ along the columns.

| | 0 | 1 | 2 | $A$ total |
|---|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 3 |
| 1 | 2 | 3 | 7 | 12 |
| 2 | 3 | 2 | 7 | 12 |
| $B$ total | 6 | 6 | 15 | 27 |

Every entry is positive. The largest entry of $B$'s load vector exceeds the largest of $A$'s, while the two largest entries of $A$ sum to more than the two largest of $B$. [ServiceMenu](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceMenu.lean) builds the finite input type and proves the row counts and correspondence with isolation.

### Two sites

At capacity 81 there are exactly enough slots for all 729 requests. Every fixed pair of options leaves at least 180 unserved. Choosing $B$ first and then $A$ on labels 0 and 1, or $B$ on label 2, reduces this number to **162**. This is optimal even over simultaneous choices.

For two sites separation forces a sequential rule. Each site's choice ignores its own symbol. If both choices vary, take two labels distinguishing each choice. The opposite corners differ in both positions and agree in neither choice, contradicting separation. Therefore one choice is constant. [ServiceTwoSites](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceTwoSites.lean) and [ServiceTwoCost](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceTwoCost.lean) prove this classification and evaluate every such rule by summing over the three branches.

[ServiceTwoExample](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceTwoExample.lean) proves the optimum and a second obstruction. At capacity 144, $AA$ serves every request. Any valid mask serving all requests at 144 leaves **252** unserved at 81. Thus even allowing adaptive masks there is no single simultaneous optimizer for this pair of capacities.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ServiceTwoExample
lake env python3 -B ../../tools/witness-rigidity/replay.py ServiceTwoExampleAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/choices/pair.py
~~~

The control evaluates all 64 masks passing the single-site tests directly on all 729 inputs. Exactly 28 are valid. The four fixed costs at capacity 81 are 252, 198, 198 and 180.

### Three sites

At capacity 999 the cyclic rule below leaves **3,348** of $27^3=19,683$ requests unserved. This is optimal over all valid masks. The sequential optimum is **3,402**. Both numbers refer to actual assignments to slots, by [ServiceCycle](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceCycle.lean) (`assignment_gap`).

Call a symbol high if it is 2. At site $i$ use $A$ precisely when the next symbol is high and the following one low, with indices modulo three. Use $B$ otherwise. On the high/low bits this is the [Araújo–Feix/Baumeler–Wolf process](https://arxiv.org/abs/1507.01714) up to cyclic direction and output naming, also called the [Lugano process](https://pdf.pirsa.org/files/26030084.pdf#page=11). Here the objective is the number of unserved requests in a finite assignment problem. The choice at each site depends on the other two labels of a proposed column. A direct check on eight bit patterns proves separation, since two words with identical patterns use identical options. See [ServiceOrientation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceOrientation.lean).

**Sequential policies.** Choose any remaining site and its option before seeing that site's symbol. After observing the symbol, the next pair of choices may depend on the whole history. This definition allows arbitrary memory and changes of order. [ServiceSequential](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceSequential.lean) proves separation. For a remaining depth $n$ and accumulated load $p$ use
$$
V_0(p)=(p-999)_+,\qquad
V_{n+1}(p)=\min_c \sum_z V_n(pw_c(z)).
$$
Splitting the sum by the next symbol gives the lower bound. Combining optimal children constructs an attaining policy. [ServiceBellman](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceBellman.lean), [ServiceValue](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceValue.lean) and [ServiceSequentialCost](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceSequentialCost.lean) give the full argument and $V_3(1)=3402$. Mixing deterministic policies before the run preserves this lower bound on expected cost by linearity.

**Simultaneous policies.** For a label at any site define two features from its load.

| load | 3 | 12 | 6 | 15 |
|---|---:|---:|---:|---:|
| $u$ | 0 | 1 | 0 | 2 |
| $v$ | 0 | 1 | 1 | 0 |

Each feature has sum 2 under either choice of list, with multiplicity. For the three sites write
$$
H=\tfrac{27}{8}\left(88u_1u_2u_3
+24\sum_{\rm cyc} v_1u_2u_3-12\sum_{\rm cyc}v_1v_2u_3\right).
$$
All $4^3$ combinations satisfy $H\le(L-999)_+$, proved by integer arithmetic in [ServiceDualCell](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceDualCell.lean). Each of the seven products sums to $2^3$ over the output words of any separated rule by the [signed product identity](../masks/README.md). Hence $\sum H=27(88+72-36)=3348$ by [ServiceDual](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceDual.lean). The cyclic rule has eight columns of load 216, six of 270, twelve of 1080 and one of 3375. It meets the bound.

The restriction concerns **when the policy commits to an option**. Given a proposed column, all three choices are easy to compute. This separation alone implies no circuit or running time lower bound.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ServiceCycle
lake env python3 -B ../../tools/witness-rigidity/replay.py ServiceCycleAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/choices/triple.py
~~~

The independent control starts with the $2^{27}$ possible masks in which each site ignores its own symbol. It enumerates the 155,384 masks that pass the two-site slice tests and checks every remaining type of pair. Of the 154,952 valid masks only the two cyclic directions attain the optimum. The script also enumerates the successful columns of all 19,683 inputs for each winning rule. The Lean proof of optimality does not use this enumeration or the count of optimizers.

## Independent local capacities

Group $3b$ sites into $b$ triples. Inside each output column let $L_j$ be the product of the three loads used by triple $j$. Consider the product score
$$
\sum_x \prod_{j=1}^b \min(L_j(x),999).
$$
For each proposed column this counts tuples formed from the locally served sets. The options supplying the labels can depend on the entire column. Local capacities are essential. Clipping the product once at $999^b$ defines a different quantity.

**Exact optima.** The best simultaneous score is $16335^b$. The best sequential score is $16281^b$, even with arbitrary history dependence and interleaving across triples. The ratio is $(605/603)^b$. These identities hold also at $b=0$.

**Simultaneous upper bound.** The table $U=L-H$ from the three-site proof dominates $\min(L,999)$ pointwise. It has invariant total $19683-3348=16335$. The [local characterization](../masks/README.md#which-signed-tables-have-invariant-totals) turns this fact into no-signalling equations. The tensor product of such tables on disjoint blocks satisfies the same equations. Its total on every separated rule equals its total on the product rule. Since $U$ is nonnegative, the pointwise upper bound survives multiplication. The product cyclic rule attains equality. This argument works for every nonnegative reward with a sharp invariant upper certificate. See [SpliceTensor](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceTensor.lean), [SpliceEnvelope](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceEnvelope.lean) and [ServiceLocal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceLocal.lean).

**Sequential upper bound.** For each block track the number of uncommitted sites $n_j$ and the product $p_j$ of loads already observed. The best prospective one-block score is
$$
T(n,p)=27^n p-V_n(p).
$$
The product of these values bounds the sum of future rewards. On a move in block $j$, the sum of the child values for that factor is at most its present value. All other factors are unchanged and nonnegative. At any history one can choose an attaining move and combine the attaining subpolicies. Thus even a policy that switches blocks after every symbol cannot improve this product. [ServiceBlocks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceBlocks.lean), [ServicePotential](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServicePotential.lean) and [ServiceInterleave](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceInterleave.lean) prove this argument for arbitrary partitions, block-specific menus and nonnegative Bellman values. [ServiceClipping](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceClipping.lean) derives the recurrence for service from the deficiency recurrence. [ServiceRepetition](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceRepetition.lean) combines the results.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ServiceRepetition
lake env python3 -B ../../tools/witness-rigidity/replay.py ServiceRepetitionAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/choices/repetition.py
~~~

The control optimizes directly over the next block and choice in 27,931 states through three blocks. On two blocks it also tests two rules with choices depending on other blocks. Aligning the cycles with the capacity groups yields 266,832,225. Crossing those groups yields 236,954,889. The invariant upper table sums to the same value in both cases.

## Pooling the capacities reverses the ranking

Keep the same two lists. Repeat a fixed three-site rule $b$ times, and give each concatenated label word one capacity $999^b$. For one-triple load vector $u$ the number served is
$$
P_b(u)=\sum_{x_1,\ldots,x_b}\min\bigl(\prod_j u(x_j),999^b\bigr).
$$
The cyclic optimum for local quotas loses to the fixed list $BBB$ as early as three triples.

| Triples | Product of cyclic rules | All $B$ |
|---:|---:|---:|
| 1 | 16,335 | 15,201 |
| 2 | 289,250,433 | 284,858,937 |
| 3 | 5,384,775,366,873 | 5,603,752,442,277 |

The reversal persists asymptotically. Normalize by $19683^b$. For the cyclic product the served fraction tends to zero, while for the fixed product it tends to one. The respective errors are at most
$$
(7289113214/7290000000)^b,\qquad
(7289892223/7290000000)^b .
$$

**Power test.** To bound service from above choose $f\ge0$ with $u^{127}K\le f^{128}$ entrywise for $K=999$. Multiply over blocks and use $\min(L,K^b)^{128}\le L^{127}K^b$ for the joint load $L$. For the other direction use $u^{129}\le f^{128}K$. Whenever $L\ge K^b$, the corresponding product of $f$ is at least $L$ and bounds the unserved count. In both tests the final bound is $(\sum f)^b$. [ServicePooled](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServicePooled.lean) proves the inequalities at arbitrary integer powers. [ServiceTilts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceTilts.lean) verifies both sets of rational weights by exact arithmetic. [ServiceReversal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceReversal.lean) gives the exponential estimates and the simultaneous limit statement. [ServiceCrossover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceCrossover.lean) evaluates the first three powers.

These comparisons concern two specified products. They leave the optimum over all joint policies at the pooled capacity open.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ServiceCrossover
lake env python3 -B ../../tools/witness-rigidity/replay.py ServiceCrossoverAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/choices/pooled.py
~~~

The control evaluates the first three powers by direct enumeration and the first 40 by integer convolution. The fixed rule wins for every tested $b$ from 3 to 40. The limit proof does not rely on this finite sample.
