# Jacobian minors and quadratic observations in layers

Consider the ternary quadratic map $f(v)=v+B(v,v)$, with $B$ symmetric bilinear. An ideal $K$ is a linear subspace with $B(V,K)\subseteq K$. A descending chain of ideals from $V$ to zero gives observations in layers. Going from $K$ to $T\subset K$ reveals the value modulo $T$ after the value modulo $K$.

**If every layer has dimension at most three or has zero square, the map takes at least $2^{\dim V}$ values.** Zero square means $B(K,K)\subseteq T$ and allows unbounded dimension. There is no restriction on the action of earlier coordinates in a three-dimensional layer. Independent scalar squares attain equality.

This is a computer-assisted theorem. The transfer and chain arguments are in Lean. The local condition `Minor.Law 3` is checked by [exact finite enumeration](checks.py) and the [product rule](../tensor) outside the kernel. The [one- and two-dimensional cases and the square-zero rule](../mass) already have proofs entirely in Lean.

## A local inequality

For a single block of $k$ trits let $g(t)=Lt+H(t,t)$ with arbitrary linear part and symmetric bilinear $H$. Let $J(t)=L+H(t,-)+H(-,t)$ be its formal Jacobian.

Consider any nonzero polynomial $r(t)$ in the **linear span of the $j$-rowed minors** of $J(t)$. All coefficients in this linear combination are field constants. Write $s=\deg r$. The local requirement is that $g$ support the constant

$$
3^j(2/3)^s.
$$

Supporting $a$ means that there are nonnegative rational weights $\lambda(t)$, of total weight at most one per output, with
$$
\sum_t \lambda(t)3^{-\nu_t(p)}\ge a(2/3)^{\deg p}
$$
for every nonzero formal polynomial $p$. Here $\nu_t$ is order of vanishing. In particular $|\operatorname{im}g|\ge a$. A constant linear combination of minors is useful even if no individual minor is constant.

In Lean the space for $j=k-d$ is the span of determinants with $d$ rows replaced by constant vectors. Expanding along these rows gives a linear combination of the indicated minors. Conversely standard basis rows isolate any such minor up to sign. For $d>k$ the space is zero. For $j=0$ the empty minor is one.

### Why singular linear parts matter

The [regular three-dimensional result](../tensor) covers the case in which a derivative is invertible somewhere. However, a prior input can change the linear part in a new block. For example $g_x(t)=((1+x)t_1,t_2,t_3^2+t_3)$ has no regular point at $x=-1$. The Jacobian determinant is $(1+x)(1+2t_3)$. It gives a local requirement of 18 away from $-1$. At $-1$ its coefficient of the first power of the old displacement is $1+2t_3$, a two-rowed minor, and gives six. These are the actual image sizes. The transfer argument allows this loss at a zero of a polynomial in the old variables.

## How the inequality composes

Let $x$ denote the previous $n$ trits. The observation so far supports $2^n$. Append $k$ trits with a reading that determines the old output, and at each $x$ distinguishes everything distinguished by
$$
g_x(t)=(I+D(x))t+H(t,t),
$$
where $D$ is linear. Consider the one polynomial
$$
P(x,t)=\det(I+D(x)+H(t,-)+H(-,t)).
$$

It has total degree at most $k$ and constant term one. Take a nonzero coefficient $q(x)$ of a monomial of maximum total degree $s$ in $t$. Then $\deg q+s\le k$. At any fixed $x$, take a least-degree nonzero Taylor term of $q(x+Z)$, with exponent vector $\alpha$ of weight $d=\nu_x(q)$. The coefficient $r(t)$ of $Z^\alpha$ in $P(x+Z,t)$ is nonzero of degree at most $s$.

Expand the determinant by rows. Each term contributing to this coefficient uses exactly $d$ rows from $D(Z)$, each contributing a constant vector times an old variable. All other rows are those of $J_{g_x}(t)$. Consequently $r$ belongs to the required span with $j=k-d$. The block therefore supports at least
$$
b(x)=3^k3^{-\nu_x(q)}(2/3)^s.
$$

Multiply the old allocation by $b(x)$. For any old test $u$, apply its previous bound to $qu$. Order adds under multiplication and $\deg(qu)+s\le\deg u+k$. The new guaranteed constant is at least $2^n3^k(2/3)^k=2^{n+k}$. The [conditional composition theorem](../tensor) now combines the two allocations. The test on the old variables is chosen once. It may vanish at many inputs.

Choosing linear sections of successive ideal quotients gives exactly these readings. The previous quotient is determined since each subspace is an ideal. The cross terms with the section of the old coordinates produce $D(x)$. The general transfer theorem also permits observations with extra outputs and arbitrary offsets depending on $x$.

## Checking all three-dimensional blocks

There are $3^{27}=7,625,597,484,987$ choices of the quadratic and linear coefficients before changes of basis. Constants do not affect the test.

1. The output coordinates of the homogeneous part span a subspace of the six-dimensional space of quadrics. An invertible output change puts a basis of this subspace in the first coordinates and zeros in the rest. Enumerate such subspaces in reduced row echelon form. Close each representative under invertible changes of the three inputs, keeping the induced actions on the six monomials. Each visited subspace is removed from the list. An invertible change on either side preserves the minor spans up to substitution, by the determinant expansion for products of matrices. Invertible substitutions preserve degree and order by applying the substitution and its inverse. The allocation moves with the input points.
2. For each of 50 representatives, enumerate all 19,683 linear parts. Use weights equal to the reciprocal fibre sizes. For each profile use the [integral order calculation](../tensor) to obtain a lower bound against all polynomial tests. The 27 diagonal perturbations of $(t_1^2,t_2^2,t_3^2)$ can use the stronger product bound of eight. Each component is nonconstant and the equal shares multiply. This resolves the profile where the relaxed order calculation alone is too weak.
3. For the full determinant use the coefficients in $\det(L+zA)$, where $A=H(t,-)+H(-,t)$. They are $\det L$, the entrywise pairing of the cofactor matrix of $L$ with $A$, the pairing of $L$ with the cofactor matrix of $A$, and $\det A$. These homogeneous pieces have degrees zero through three. Check their vanishing **separately** on the grid. Within degree three the only monomials that reduce are the pure cubes, and each reduces to a different linear monomial. Evaluation is therefore injective on each homogeneous piece. Mixing the degrees first would lose this property.
4. For minors of size one and two, start with the row space of the highest homogeneous coefficients across the entries or cofactors, then add successively lower degrees. A linear combination cancelling all terms above degree $s$ while keeping some term at degree $s$ exists exactly when adding the degree-$s$ rows increases the rank. Use the smallest such $s$. If the numerical bound already reaches $3^j$, no rank test is needed.

The determinant columns count representative and linear-part pairs. The zero column means **identically zero**.

| Quadratic span dimension | Subspaces | Representatives | Zero | Degree 0 | Degree 1 | Degree 2 | Degree 3 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 8,451 | 11,232 | 0 | 0 | 0 |
| 1 | 364 | 4 | 13,932 | 5,184 | 59,616 | 0 | 0 |
| 2 | 11,011 | 15 | 13,689 | 648 | 18,468 | 262,440 | 0 |
| 3 | 33,880 | 30 | 729 | 0 | 0 | 18,954 | 570,807 |

All 984,150 representative pairs pass. The computation encounters 288 distinct fibre profiles. The coverage count assigns $\prod_{i=0}^{r-1}(27-3^i)$ spanning ordered triples of output quadrics to each subspace of dimension $r$.

## Consequences and limits

For the [OpenGoat question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2), take a legal flat on which the derivative at the centre has a left inverse. Project with that inverse to obtain a normalized quadratic. If this product admits the chain above, the legal image has at least $2^m$ values for a flat of dimension $m$. In particular the criterion applies to every four-dimensional normalized product with a nonzero proper ideal. The separate [four-dimensional calculation](../four) also covers the irreducible case for the bare count.

A smallest failure of the [weighted assertion](../mass) would have every nonzero ideal of dimension at least four and none of square zero. This uses minimality for the weighted assertion. A bound on the number of outputs of smaller maps by itself is insufficient.

The local minor condition is open in higher dimensions here. Proving it for every $k$ would already imply the full normalized image bound by taking $j=k$ and the determinant, which is one at zero. The [unconditional group theorem](../kernels) continues to apply without any local condition.

## Reproduction

[The Lean audit](../../MinorAudit.lean) lists the results. The main entries are `transfer`, `coefficient`, `assemble`, `layer`, `Chain.sharp`, `obstruction` and `flat`. From `lean/mettapedia` run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py MinorAudit
```

From this directory, with NumPy available, run

```sh
python3 -B checks.py
python3 -B ../kernels/export.py minors > Minors.lean
```

The Mathlib-only export also passed Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
