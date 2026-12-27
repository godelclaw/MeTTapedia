# Summing ordered histories by the distinctions they leave

Remove disjoint nonempty blocks of a finite set, in any order. Stopping is always possible. A history pays the product of its block weights times $g(U)$, where $U$ is the unused set. The terminal observation $g$ can be arbitrary.

Let $F(S)$ denote the sum of all history weights starting from $S$. A fixed partial partition $P$ has $|P|!$ different orderings. With $A$ any fixed family of allowed blocks and $w$ any block weights in a commutative semiring, one identity explains the multiplicity.

$$
\begin{aligned}
F(S)&=\sum_{P}|P|!\left(\prod_{B\in P}w(B)\right)g\left(S\setminus\bigcup P\right)\\
&=g(S)+\sum_{\varnothing\ne B\subseteq S,\ B\in A}w(B)F(S\setminus B).
\end{aligned}
$$

The first line sums over unordered families of disjoint nonempty allowed blocks contained in $S$. In the second line, distinguish the first block. The factor $|P|!$ is exactly $|P|$ choices times $(|P|-1)!$. Induction by strict decrease gives uniqueness on just the reachable sets. In particular with terminal and block weights one and minimum block size $q>0$ the count depends only on the size of the ground set.

$$
T_q(n)=1+\sum_{j=q}^n\binom nj T_q(n-j).
$$

## The signed formula

Suppose an observer on a finite ground set $D$ has image $S$. Write $E(U)$ for the union of the fibres over $U\subseteq S$. The available blocks are **all nonempty unions of fibres**. Take values in any commutative ring, with $a(\varnothing)=1$ and $a$ multiplicative on disjoint unions. Give $E(B)$ weight $-a(B)$. Then

$$
F(E(S))=\sum_{U\subseteq S}(-1)^{|S\setminus U|}a(S\setminus U)\,g(E(U)).
$$

This replaces all ordered partial partitions by one term per observable remainder. It needs no division, no assumption that the weights are units and no restriction on the terminal observation. The Lean statement even allows an abstract realization $E$ that respects differences and exactly indexes the available blocks on each reachable set.

To prove it, move the first-block terms to the other side. Including the empty block gives

$$
g(E(U))=\sum_{T\subseteq U}a(U\setminus T)F(E(T)).
$$

Substitution into the signed formula collects the factor $a(S\setminus T)$ independently of the intermediate set $U$. The remaining sum of signs on $[T,S]$ vanishes unless $S=T$. This is Boolean Möbius inversion, as in the general [incidence algebra framework of Rota](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/rota1.pdf). The application here is the identity with ordered histories and arbitrary terminal observations.

**Full covers.** Taking $g(U)=[U=\varnothing]$ and $a(B)=(-1)^{|E(B)|}$ gives the signed total $(-1)^{|D|+|S|}$. In the permutation application the image consists of nontrivial cycles and $D$ consists of moved points. This recovers the sign used in [Houston, Goucher and Johnston, Eq. 11](https://arxiv.org/abs/2301.06586).

**Failure tests.** On two singleton fibres take both singleton charges equal to one, and require a full cover. With joint charge one the two orders and the joint block give $2-1=1$. At joint charge two they give zero. Omitting the joint block gives two. The formula needs both multiplicativity and the specified block family. If the terminal observation distinguishes two orders with the same unused set, a single $g(U)$ cannot describe it. These equalities concern weighted sums, with no transfer to arbitrary circuit complexity.

[Masked determinants](masks/) apply the full-cover formula to an explicit permanent identity over every commutative ring.

## Reproduction

```sh
python3 -B tools/witness-rigidity/compatible/priced/permutations/blocks/check.py
cd lean/mettapedia
lake build Mettapedia.Combinatorics.WitnessRigidity.BlockMobiusObserver
lake env python3 -B ../../tools/witness-rigidity/replay.py OrderedBlocksAudit BlockMobiusAudit
```

The independent enumeration checks every block-size cutoff from one to seven on at most seven points. It then tests all 38,271 residual coefficients for every map from an $n$-set to itself through $n=5$, including zero charges.

The formal path is `OrderedBlocks.first` → `unfold_eval` → `BlockMobius.zeta`. The latter combines with `interval` → `inverse` to give `transform`, then `exactCover` → `signed` → `signed_observer`. The count uses `number_step`, `recurrence` and `ground`.
