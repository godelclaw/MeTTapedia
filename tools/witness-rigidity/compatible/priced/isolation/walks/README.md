# Nearly uniform sums after arbitrary erasures

A program may choose its inspected positions adaptively. A useful address map needs a bound that holds for every set of positions. We start with the distribution of a single sum and carry the bound through changes of coordinates and erasures.

## A pointwise estimate from finite averaging

Fix an integer $p\ge 2$. Sum $4p^8$ independent fair bits modulo $p$. At every residue the probability is between $(1-1/p^2)/p$ and $(1+1/p^2)/p$. In at most $p$ independent blocks, **every** vector of residues occurs and the probability of any event is at most $p/(p-1)$ times its probability under the uniform law.

Here is a short energy argument. Let $A$ average a function with its translate by one, and let $D$ subtract that translate. With $E(f)=\sum_i f_i^2$,

$$
4E(Af)+E(Df)=4E(f).
$$

Since $A,D$ commute, $E(DA^nf)$ decreases weakly in $n$. Summing the identity gives $nE(DA^nf)\le 4E(f)$. Start at a point mass. At the stated time, every adjacent difference is at most $1/p^4$ in magnitude. Walking around the cycle bounds the spread by $1/p^3$. The average probability is $1/p$. For $d\le p$ blocks the pointwise upper factors multiply, and $(p^2-d)(1+1/p^2)^d\le p^2$ by induction.

[WalkMixEnergy](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixEnergy.lean) works for arbitrary permutations. [WalkMixCycle](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixCycle.lean), [WalkMixResidue](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixResidue.lean) and [WalkMixAtom](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixAtom.lean) connect the energy estimate to actual finite counts. [WalkMixProduct](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixProduct.lean), [WalkMixNear](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixNear.lean) and [WalkMixBlock](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixBlock.lean) prove the product estimate, the event version and preservation by surjections with equal fiber sizes. All arithmetic here is rational or integral.

For background see [Levin, Peres and Wilmer on mixing times](https://www.stat.berkeley.edu/~aldous/260-FMIE/Levin-Peres-Wilmer.pdf). The walk here stays or moves **forward**. The polynomial length is a sufficient bound chosen for a simple pointwise argument.

Run `python3 -B residue.py` here for an independent calculation using cyclic polynomial multiplication. It checks small powers against binomial sums and the full stated lengths for moduli 2 through 5, including $1{,}562{,}500$ bits for modulus 5.

[Lean declaration audit](../../../../WalkMixBlockAudit.lean)

## Explicit columns surviving erasures

Let $p$ be prime, $d\le p$, $k=4p^8$ and $w=pk$. Use $w$ copies of each column

$$
(1,a,\dots,a^{d-1}),\qquad a\in\mathbb F_p,
$$

at distinct Boolean input positions. Take any subset $U$ of at least $(d+1)w$ positions. Sum the columns at the ones in $U$. The map from full Boolean words to $\mathbb F_p^d$ is surjective, and the fraction mapping into any event is at most $p/(p-1)$ times its uniform fraction.

Indeed at least $d$ column types have at least $k$ representatives in $U$. Otherwise the large types give at most $(d-1)w$ positions and the other types contribute at most $pk=w$. Reserve $k$ positions of each of $d$ such types. The [Vandermonde basis property](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/lectures/lect12.pdf#page=3) makes the sum over the reserved positions a bijective linear transform of the vector of independent residues.

To include the other positions, average over all ways of toggling the reserved bits. For each fixed starting word this gives a translate of the same law. For each fixed toggle mask the map on full words is a permutation. This double count preserves the bound without any assumption that reaching a particular machine state leaves the bits independent. For a state one must separately prove that its histories share a fixed set of inspected positions and lie in the relevant event.

[WalkMixRows](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixRows.lean), [WalkMixMove](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixMove.lean) and [WalkMixReserve](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixReserve.lean) prove this argument for arbitrary embedded disjoint blocks and any bijective synthesis map. [WalkMixMany](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixMany.lean) counts the heavy types and [WalkMixPowers](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixPowers.lean) proves `powers_mix`.

Run `python3 -B powers.py` for 98 small bases, 2,373 shortened mask profiles and 40 exact distributions with varying numbers of extra columns. Over the composite modulus four, the two distinct columns indexed by zero and two realize just eight of sixteen vectors.

[Lean declaration audit](../../../../WalkMixPowersAudit.lean)
