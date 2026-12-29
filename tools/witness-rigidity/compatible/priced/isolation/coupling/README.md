# Coupling the choices on a neighborhood

Suppose a right vertex is present exactly when its neighbors are absent in one sample. We would like many of those same neighbors to be present in a second sample. Each sample separately has a prescribed product distribution. How much conflict can we force by correlating them?

## The exact one-event problem

Let $P$ be an event and $f$ any real score on a nonempty finite uniform space. [FiniteCouplingDual](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingDual.lean) proves an attained equality
$$
\max_{\sigma}\mathbb E[1_P(x) f(\sigma x)]
=\min_{a\in\mathbb R}\left(\Pr(P)a+\mathbb E (f-a)_+\right)
$$
over permutations $\sigma$ of the space. The left side is a finite rearrangement problem. For positive event mass the right side is the mass times an upper tail average, as in the [Rockafellar–Uryasev variational formula](https://sites.math.washington.edu/~rtr/papers/rtr187-CVaR2.pdf). The equality also holds at mass zero. [FiniteCouplingOrder](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingOrder.lean) maps $P$ onto a set that includes every point scoring above a quantile and fills the remaining places from ties. No additional random variable is necessary.

For nonnegative integer $f$, take $P=\{f=0\}$ and assume $\Pr(f>1)\le\Pr(P)$. Write $e=\Pr(P)$ and $u=\mathbb E f$. Then the maximum is
$$
\min(u,u-1+2e).
$$
All scores above one fit, and any omitted positive scores are ones. Equivalently a minimizing threshold is zero or one. [FiniteCouplingOptimum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingOptimum.lean) proves the identity. The hypothesis matters. With three independent fair bits and their sum as score, the formula gives $3/4$ and the optimum is $3/8$.

## The loss per missing neighbor

For $m$ independent coins with active probability $p$ and inactive probability $q=1-p$, let $f$ count active coins. The condition becomes $q\le (2q+mp)q^m$ when $q>0$. It suffices to check this at the largest $m$ under consideration. See [FiniteCouplingCoin](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingCoin.lean) and [FiniteCouplingCapacity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingCapacity.lean).

Now let $m+b=d$. Suppose $dp\ge1$ and $q^d\le3/8$. The benefit of the $m$ assigned neighbors, when another $b$ independent coins must all be inactive, satisfies
$$
q^b\min(mp,mp-1+2q^m)\ge dp-1+2q^d-dp^2 b .
$$
For the first branch use $q^b\ge 1-bp$ and $bp(1-bp)\le1/4$. For the second, $(mp-1)q^b\ge mp-1-bp(dp-1)$ holds for either sign of $mp-1$. The formal lemma is in [FiniteCouplingLoss](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingLoss.lean).

[FiniteCouplingScale](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingScale.lean) takes $d=100$ and $p=21/1838$, realized by a uniform symbol in a disjoint sum of alphabets of sizes 21 and 1817. For every $m\le100$ the capacity condition holds, and the gain is at least
$$
0.77637 - 0.013055(100-m).
$$
All decimals are exact rationals. A coupling on one neighborhood can interact with the choices at other vertices. Applying this bound simultaneously requires a separate compatibility argument.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingDual Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingScale
lake env python3 -B ../../tools/witness-rigidity/replay.py FiniteCouplingScaleAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coupling/tail.py
~~~

The control exhausts permutations for 6,144 score and mass combinations including ties and negative scores. It also counts strings by integer multiplicity at all 101 group sizes. The affine estimate has its least slack at 100.

## Simultaneous gains with overlapping neighborhoods

Fix a collection of neighborhoods $D_j$ of at most 100 coordinates each, indexed by $j\in S$, and a set $T$ of coordinates that must stay fixed. For a home word $x$ use a single permuted guest word $\sigma x$ for the whole collection. A neighborhood gains one unit per active home coordinate in it if its guest neighborhood is empty, and zero otherwise.

Write $L=(\bigcup_{j\in S}D_j)\setminus T$. [FiniteCouplingAssign](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingAssign.lean) proves that some permutation fixing every coordinate in $T$ has expected total gain at least
$$
0.77637|S|-0.013055(100|S|-|L|).
$$
The loss term counts missing incidences, fixed coordinates and repeated uses of the same external coordinate.

Assign each element of $L$ to one neighborhood containing it. Within the resulting disjoint groups, perform the optimal permutations independently. [FiniteCouplingBlocks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingBlocks.lean) glues them to a permutation on all words. The remaining members of each neighborhood still need to be inactive. Even if they are assigned to other groups, uniformity of the **guest** word makes these coin tests independent of the local gain on the assigned group. To see this, use the inverse permutation to recover the home values of the group from the guest values of just that group. [FiniteCouplingPassive](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingPassive.lean) proves the identity and [FiniteCouplingCompatible](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingCompatible.lean) sums the contributions with the incidence bound.

### Why optimizing each neighborhood separately can fail

Take three coordinates with active probability $1/4$ and the three two-element neighborhoods. For a single pair, at most $7/16$ of home words have a hit, and $9/16$ of guest words are clear. A permutation can put every home hit opposite a clear pair. If all three pairs attain that full gain simultaneously, **any** active home coordinate forces all three guest coordinates to be inactive. This requires mapping 37 of the 64 words into 27. The same marginal obstruction applies to randomized couplings.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingAssign
lake env python3 -B ../../tools/witness-rigidity/replay.py FiniteCouplingAssignAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coupling/groups.py
~~~

The control checks 225 permutations on four-letter words with one fixed coordinate, including overlapping neighborhoods. Of 450 neighborhood bounds, 121 are strict. It also checks the three-coordinate obstruction.
