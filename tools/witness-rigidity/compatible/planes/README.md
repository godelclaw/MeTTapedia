# Two new ternary coordinates at a time

Let $B$ be a commutative bilinear product on a finite ternary vector space $V$. Put $f(x)=x+B(x,x)$, $m=\dim V$. An ideal $K$ is a subspace with $B(V,K)\subseteq K$. Write $K^2$ for the span of products of two elements of $K$. This is also the span of their squares, by polarization. No associativity is assumed.

**An ordered sufficient condition.** Suppose a descending chain of ideals from $V$ to zero has steps of codimension one or two. At each step $K\supset T$ of codimension two suppose the squares from $K$ span $K/T$ after projection. Then $|f(V)|\ge 2^m$. At every intermediate $T$ and every subspace $S$, the projected output modulo $T$ takes at least $2^{\dim S-\dim(S\cap T)}$ values on $S$.

**An obstruction with no ordering hypothesis.** In a smallest counterexample to $|f(V)|\ge2^m$, every ideal $K$ of dimension two satisfies

$$
\dim K^2 \le 1,\qquad B(K^2,K)=0.
$$

The [one-direction theorem](../flags) already rules out invariant lines in such a counterexample. Both reductions concern a smallest counterexample among normalized quadratic maps. A bound for those maps suffices for the [ternary separation problem](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2) via [restriction and projection](../products). The converse implication is not assumed.

## Two parallel lines

In any affine translate of $K$, consider any map $Lx+B(x,x)$, allowing a different output space and an arbitrary linear $L$. If two of the square values in $K$ are independent, this map takes at least four values there.

Indeed one can find $u,v\in K$ with $B(v,v)$ and $B(u,v)$ independent. Start with independent squares of $a,b$. If their mixed product is nonzero it is independent of at least one of them. If it is zero, use $v=a+b$ and $u=a$. Choose a linear functional $p$ killing $B(v,v)$ and taking $B(u,v)$ to one.

On the parallel lines $x+ru+tv$ this scalar reading is affine in $t$, with slope $c+2r$. One line therefore gives three different readings. On another the reading is constant, while the vector output still has the nonzero square coefficient $B(v,v)$, giving at least two values. At most one can duplicate the three already counted.

For an ideal step project this argument modulo $T$. On a subspace $S$ the visible dimension can grow by zero, one or two. For a gain of two, $(S\cap K)+T=K$ by the dimension formula. Since the new reading is constant on cosets of $T$, each old value visible on $S$ still sees all four refinements. A gain of one uses the [single-direction count](../flags) and the old bounds on every subspace. This proves the chain theorem.

## When the squares span only one line

Assume the sharp bound holds on all smaller spaces. For any nonzero ideal $K$, projection modulo $K$ satisfies the subspace bound by [linear compression](../flags). In a two-dimensional ideal, two independent squares would already finish the proof. Consider the case $K^2=\langle e\rangle$ and $B(e,K)\ne0$.

Choose $u$ completing a basis of $K$. When $B(e,e)\ne0$, adjust $u$ by a multiple of $e$ to make $B(e,u)=0$. Otherwise choose $u$ with $B(e,u)\ne0$. Let $p(e)=0,p(u)=1$ for an output functional $p$.

* On every coset $x+K$ the map $f$ takes at least two values because some square is nonzero.
* Restrict $x$ by the single linear equation $p(B(x,u)+B(u,x))=0$. Now $p(f(x+su+te))$ has coefficient one on $s$ and is affine in $s,t$. Change the second direction to $v=e-cu$, where $c$ is the coefficient on $t$. The new rows $x+su+tv$ have distinct readings as $s$ varies, each independent of $t$.
* If $B(v,v)\ne0$, each row has at least two outputs. Otherwise $B(u,v)\ne0$ by the choice of axes. Indeed vanishing of both would give $B(e,v)=0$, which contradicts the choice of $u$ in either case. The vector slope along $v$ changes injectively with $s$, so at least two rows each give three values.

Thus every projected output has at least two refinements, and every projected output represented on the slice has at least six. There are at least $b=2^{m-2}$ projected outputs in total and at least $b/2$ on the slice. The refinements number at least $2b+4(b/2)=2^m$. This proves the obstruction.

## Checks beyond the hypotheses

[checks.py](checks.py) first computes the image sizes of all $3^6$ homogeneous two-coordinate quadratics on a plane with all $3^4$ linear perturbations. The minimum sizes for square span dimension zero, one and two are respectively 1, 2 and 4.

For an additional test take a base map $g$ on $r$ trits and append a plane with coordinates $s,t$. Use

$$
(x,w)\longmapsto (g(x), A(x)w+Q(w)+c(x)),\qquad A(0)=I,
$$

where $w=(s,t)$ and $A$ is affine. The offset $c$ can be arbitrary. In each fibre of $g$ take the maximum plane image size among the inputs in that fibre. The sum of the maxima is a lower bound independent of the offsets. The table gives the **minimum of this lower bound** over all $3^{4r}$ affine matrix choices for each column.

| Base | $r$ | Target | $Q=0$ | $Q=(t^2,0)$ | $Q=(s^2,0)$ |
|---|---:|---:|---:|---:|---:|
| Two field factors | 2 | 16 | 16 | 17 | 16 |
| Dual numbers | 2 | 16 | 24 | 24 | 20 |
| Three field factors | 3 | 32 | 32 | 34 | 32 |
| Dual numbers and one field | 3 | 32 | 40 | 41 | 32 |
| [Nine-value map](../products) | 3 | 32 | 43 | 44 | 38 |

The first two columns of plane types have $B(K^2,K)=0$ and remain outside the obstruction. The checks concern the displayed bases only. They are separate from the Lean proofs.

## Verification

The [audit](../../PlaneAudit.lean) names the results in `Mettapedia.Combinatorics.WitnessRigidity.Plane`. The main entries are `Two.four`, `jump`, `Layers.sharp`, `Axes.six`, `third_bound` and `obstruction`. The proofs use the previous subspace invariant and elementary finite-field linear algebra. From `lean/mettapedia` run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py PlaneAudit
```

From this directory the finite checks use NumPy. The proof export requires only the Python standard library.

```sh
python3 -B checks.py
python3 -B ../kernels/export.py planes > Planes.lean
```

The standalone proof also passed Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
