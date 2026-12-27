# Exact permanent tensor rank over the integers at odd scales

For a commutative ring $R$ write $r_R(d,n)$ for the least number $r$ of terms with
\[
  \sum_{t=1}^r c_t \prod_{i=1}^n A_t(i,u(i))=d\,[u\text{ is bijective}]
\]
for every map $u:[n]\to[n]$. This is ordinary tensor rank by rows, or equivalently by columns. We count products of linear forms, one per row.

**Theorem.** For every $n\ge0$,
\[
 r_R(d,n)=2^n-n
 \qquad\text{if some unital ring map }p:R\to\mathbb F_2\text{ has }p(d)\ne0.
\]
The upper bound holds over every commutative ring at every scale. In particular every odd integer scale has this exact rank over the integers, and scale one has this rank modulo every positive even modulus. At size four this gives **12** over $\mathbb Z$, $\mathbb F_2$ and $\mathbb Z/4$. The hypothesis on the map is important. A residue field of larger size in characteristic two does not itself supply such a map. At even integer scales the count can drop, as in [dimension three](../../three/).

## Lower bound

Apply $p$ entrywise. Multiply the identity for each $u$ by $\prod_i X_{i,u(i)}$ and sum over all maps. The right side becomes the determinant over $\mathbb F_2$. Each term on the left becomes one product of linear forms on the rows. Whenever the rows are independent, some summand must be nonzero. Its factors then all pass their respective nonvanishing tests. The [binary frame cover theorem](../) gives $r\ge 2^n-n$. In dimension four, the largest possible support on the 20,160 ordered bases is 1,688. This argument counts only supports. No disjointness or lack of cancellation is assumed.

## A signed lift

For a subset $S\subseteq[n]$ take
\[
 c_S=d(-1)^{n-|S|},\qquad A_S(i,j)=[j\in S]-[i=j].
\]
Remove every singleton subset since its named row vanishes. This leaves $2^n-n$ terms.

* If a column is missing from $u$, toggling it in $S$ reverses the weight without changing the product. Perform this cancellation in the full subset sum before removing zero terms.
* If $u$ is a permutation, exactly the set of moved indices survives. Each fixed point contributes $-1$. These signs cancel the sign of the weight, leaving $d$.

The proof over $\mathbb Z$ passes to every commutative ring and allows arbitrary integer weights in the lower bound. Over the binary field the supports in this construction also give a matching minimum cover of the ordered bases.

## Sources and scope

[Houston, Goucher and Johnston](https://arxiv.org/abs/2301.06586) give the characteristic-two construction and the binary size-four rank. [Ragel](https://arxiv.org/abs/2612.14642) proves the general binary rank by counting supports on invertible matrices. We use that covering argument, the exact hyperplane recurrence proved here and the displayed signed version of the subset formula. [Zigler's odd-scale argument](https://opengoat.com/c/pnp/t/bda28fcf9ad160b37af4bcee5317443d31bcbd9fd04ad0044a781fb1219c3a1a) obtained the lower bound $3\cdot2^{n-2}$ for $n\ge4$. At dimensions five, six and seven it gives $24,48,96$ while the exact values are $27,58,121$. The [size-four discussion](https://opengoat.com/c/pnp/t/1ab1b3699dc1f457a4dc2a2795f6d0c0108bc827c07d472588150555b7bf832a) already contained the answer twelve and requested a formal lower bound. No claim follows here about general Boolean circuits or sums of masked determinants.

## Verification

The [Lean modules](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use prefix `IntegralPermanent`.

| Module | Contents |
|---|---|
| Evaluation | Formula on all functions and multilinear expansion |
| Lower | Binary determinant and the cover implication |
| Toggle, Identity | Cancellation and unique contribution |
| Exact | Upper bound, odd integer rank, size four and binary rank |
| Residue | Transfer to other rings, all even moduli and modulus four |

[Independent tests](check.py) check every coefficient through dimension six, including missing-column pairs, the moved subset, every surviving term, five signed scales modulo four and a control omitting the weight signs.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanentResidue
lake env python3 -B ../../tools/witness-rigidity/replay.py IntegralPermanentAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/permutations/frames/integer/check.py
```
