# Integer tensor rank at every scale in dimension three

Give each row of a three-by-three matrix its own factor. For every map $u$ from rows to columns, require
\[
  \sum_{r=1}^R c_r\prod_i A_r(i,u(i))=d\,[u\text{ is bijective}]
\]
with all coefficients and entries integral. At **every nonzero integer scale** $d$, the least $R$ is **four if $4\mid d$, five otherwise**. At scale zero the empty sum works. In particular $d=2$ needs five terms even though reduction modulo two gives the zero tensor.

This answers the size-three proof request in [the OpenGoat discussion](https://opengoat.com/c/pnp/t/1ab1b3699dc1f457a4dc2a2795f6d0c0108bc827c07d472588150555b7bf832a). Zigler gave the count and reported two finite checks for the residue-two obstruction. We give an independent integral proof that does not require checking unsatisfiability. It proves divisibility for decompositions over the integers. It leaves open whether the same argument works over the ring of residues modulo four.

## The single dependency

Absorb $c_r$ into the first factor and write the three factors as columns $X_r,Y_r,Z_r$. Use indices $0,1,2$. Set $M_r=Y_r Z_r^\top$. Assume $d\ne0$ and $R\le4$.

* The three columns $(M_r(j+1,j+2))_r$ for cyclic $j$ map under $X$ to the columns of $dI$. Hence $\operatorname{rank}_{\mathbb Q}X=3$.
* Every diagonal vector $(M_r(j,j))_r$ and skew vector $(B_r(j,k))_r$, with $B_r=M_r-M_r^\top$, belongs to $\ker X$. The kernel has dimension at most one. All cross products of corresponding coordinates of any two such vectors agree.

Suppose $B_r(p,q)\ne0$ for some term. For **every** term $s$,
\[
 B_r(p,q) M_s(u,i)=B_r(u,q) M_s(p,i)+B_r(p,u) M_s(q,i).
\]
For $s=r$ this follows by expansion. When $B_s(p,q)\ne0$ transfer the identity for $s$ by proportionality. Otherwise all skews and diagonals at $s$ vanish. A symmetric rank-at-most-one matrix with zero diagonal vanishes, proving this case too. Take $u$ the third index and $i=p$. Sum with coefficients $X_{qs}$. This gives $d B_r(p,q)=0$, a contradiction.

Thus every $M_r$ is symmetric. Each square $M_r(i,j)^2$ is the product of the corresponding diagonal entries. Some diagonal vector is nonzero, proving $R\ge4$. Each diagonal vector is nonzero since each index must occur in a nonzero entry. They are proportional, so choose a common position $s$ where all three are nonzero.

## Extracting the factor of four

Write $(A,B,C,D)_r=(M_r(1,2),M_r(0,2),M_r(1,0),M_r(0,0))$. For each $r$ form
\[
 (P,Q,U,V)=(A_rD_s,B_r C_s,C_r B_s,D_r A_s).
\]
They have equal squares by the diagonal formulas and proportionality. Also $PV=QU$ by the product form. The sum is either $0$ or $4P$, since an even number of signs must change. Without the product identity a sum of $2P$ is possible.

Multiply by $X_{0r}$ and sum. The last three terms sum separately to zero. The first gives $dD_s$. But each summand of the combined sum is a multiple of $4D_s$, so $4\mid d$. This cancellation takes place over the integers.

## Relation to other results

The four-term construction is [Glynn's formula](https://doi.org/10.1016/j.ejc.2010.01.010) with denominators cleared. The five-term construction below uses only entries in $\{-1,0,1\}$ at scale one. Five-term formulas were already known. [Krishna and Makam](https://arxiv.org/abs/1801.00496) give the characteristic-two rank, which implies the odd-scale lower bound.

There is also a short general consequence of Theorems 1.1 and 4.1 of [Liu's preprint](https://hexagonmath.org/pdf/2611.01113v1). For $n\ge3$ and nonzero scale $d$, a decomposition over the integers of length at most $2^{n-1}$ would be shortest over the rationals. By the classification, each term comes from a common diagonal rescaling of the sign grid, with its weight determined uniquely. On the identity permutation each term therefore contributes $d/2^{n-1}$, since the product of signs is canceled by the weight and the product of diagonal scalars is the same in every term. Integrality forces $2^{n-1}\mid d$. The converse follows by scaling Glynn. This paper implication for general $n$ is separate from the self-contained Lean proof for three. None of these rank lower bounds restricts arbitrary circuits that share intermediate expressions.

## Checking the result

The [Lean files](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) have prefix `IntegerThree`. Kernel, Relations and Symmetry prove the one-dimensional kernel bound and termwise symmetry. Squares, Corners and Scale deduce divisibility. Exact gives both constructions. Tensor proves `rank_exact` and `residue_two` in the all-maps formulation above. [Separate tests](verify.py) include every map, deletion of each term and skew identities on 15,625 pairs of factor vectors. The five-term example violates termwise symmetry.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.IntegerThreeTensor
lake env python3 -B ../../tools/witness-rigidity/replay.py IntegerThreeAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/permutations/three/verify.py
```
