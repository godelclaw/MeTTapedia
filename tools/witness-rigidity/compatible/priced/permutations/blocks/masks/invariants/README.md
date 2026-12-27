# Which rows make a determinant coefficient vanish?

[Houston, Goucher and Johnston, Eq. 11](https://arxiv.org/pdf/2301.06586#page=5) expand a determinant using partial partitions. A map $f:I\to I$ indexes a product $\prod_i X_{i,f(i)}$. For a permutation the coefficient is its sign. For any other map the coefficient is zero.

We refine this calculation by **marking each covered row** $i$ with an arbitrary scalar $z_i$. Keep the [same masks and weights](../) and multiply each summand by $\prod_{i\in\bigcup P}z_i$. For a fixed $f$ define

- $M=\{i:f(i)\ne i\}$, the moved points,
- $B=f(M)$, the required targets,
- $L=M\setminus B=I\setminus f(I)$, the missed points.

If $B\nsubseteq M$, the coefficient vanishes for every marking. Otherwise let $c$ count the classes in $B$ of points indistinguishable by all predicates invariant under $f$. Equivalently these are the weak components of the functional graph on $M$. The coefficient over **any commutative ring** is

$$
(-1)^{|B|+c}\ \prod_{i\in B}z_i\ \prod_{i\in L}(1-z_i).
$$

Thus every individual missed image causes cancellation at $z_i=1$. If all markers are $1+t$, the order of vanishing at $t=0$ is exactly $|L|$ over the integers. With $f=(2,1,1)$, in one-based image notation, the polynomial is $-z_1z_2(1-z_3)$. Fixing the first two markers at one exposes precisely the third.

## A stronger identity for arbitrary observations

Let $g(S)$ be any weight depending on the covered set $S$, including one that couples different rows. The coefficient is the signed finite difference

$$
(-1)^{|B|+c}\sum_{T\subseteq L}(-1)^{|T|}g(B\cup T).
$$

Indeed $B\subseteq S\subseteq M$ is necessary. A covered row moves inside its block, and every moved row must hit a covered column. The observer at $i$ records the truth values at $i$ of all predicates $p$ satisfying $p(x)\leftrightarrow p(f(x))$. It is constant along each edge. Distinct weak components are distinguished by membership in one of them.

For a passing partition and any block $C$, the predicate **the successor belongs to $C$** is invariant on the entire domain. On $S$ it agrees with membership in $C$. Thus every block is a union of observer fibres on $S$. Conversely a full partition of $S$ by such unions passes. No singleton occurs because each selected point moves to another selected point in the same fibre. Every available $S$ has the same observer image as $B$.

The [signed cover formula](../../) now gives $(-1)^{|S|+c}$ separately at **every** $S$ in the interval. This proves the finite difference and, by the product expansion, the marker formula. For constant observation one, the non-bijective case vanishes. The permutation case uses the independently checked [cycle coefficient](../). Expansion over all maps gives Eq. 11.

## Prior work and checks

The original proof toggles one missed point. [Bement's exposition](https://pbement.com/posts/det_houston.html) describes cancellation by the choice of leaves. Here the exact subtotal at each covered set gives the action on an arbitrary observation, together with the multivariate formula. These are identities for this expansion, without a lower bound for unrestricted computation.

```sh
python3 -B tools/witness-rigidity/compatible/priced/permutations/blocks/masks/invariants/check.py
cd lean/mettapedia
lake build Mettapedia.Combinatorics.WitnessRigidity.InvariantMaskIdentity
lake env python3 -B ../../tools/witness-rigidity/replay.py InvariantMaskAudit
```

The independent enumeration checks every map through $n=6$. At six points, 23,160 of 46,656 maps have feasible coverage, giving 94,320 nonzero subtotals. The script constructs the components by joining edge endpoints and tests four different marker assignments. The Lean proof uses invariant predicates directly.

The dependency chain in `InvariantMask` is `constant` and `test` → `preserves` → `fibre` → `subtotal` → `difference` → `marker` → `eliminate` → `all_maps` and `project_all` → `determinant`.
