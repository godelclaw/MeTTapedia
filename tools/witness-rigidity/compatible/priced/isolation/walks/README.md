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
