# Collision counts, triangular maps and four-dimensional layers

**Any ternary quadratic map $f(v)=v+B(v,v)$ with a chain of ideals from the whole space to zero, each layer of dimension at most four or with zero square, takes at least $2^{\dim V}$ values.** The conclusion is sharp. For independent coordinate squares with a linear term the image has exactly this size.

The [minor condition](../minors) now holds in dimension four, with arbitrary linear parts, including maps singular at every point. It gives the layer theorem via `Minor.Chain.sharp`. This is a computer-assisted result. The algebraic bounds below are in Lean. The four-dimensional reduction, enumeration and identification of the last exceptional map are outside the kernel.

There are also two general results independent of the enumeration.

* An arbitrary observation of $D=3^k$ inputs with at most $5D/3$ ordered collisions supports $2D/3$. For example, squaring one trit and copying all others attains both bounds.
* A quadratic map from $k$ trits to $k$ trits with nonzero formal Jacobian determinant of degree $s\le 1$ supports $D(2/3)^s$. This applies in every dimension.

## Why count collisions?

An observation $f$ **supports** $a$ if there exist nonnegative rational weights of total at most one per output satisfying, for every nonzero formal polynomial $p$,
$$
\sum_x \mu(x) 3^{-\nu_x(p)}\ge a(2/3)^{\deg p}.
$$
Here $\nu_x$ is the order of vanishing. Taking $p=1$ gives $|\operatorname{im}f|\ge a$. The same weights must work for all tests. This is what allows an earlier observation to be combined with a later one, even when the later observation depends on the earlier input.

Let $m_x=|f^{-1}(f(x))|$. The number of ordered collisions, **including the diagonal**, is $E=\sum_x m_x$. By the [entropy bound](../tensor) and concavity of the logarithm, the weights $1/m_x$ support $D^2/E$. The theorem `by_collisions` implements this rule.

For $f(x)=Lx+H(x,x)$ let $J(t)d=Ld+H(t,d)+H(d,t)$. With no symmetry assumption on $H$,
$$
E(f)=\sum_t |\ker J(t)|\le E(x\mapsto H(x,x)).
$$
Indeed, the pair $(t+d,t-d)$ is a collision exactly when $J(t)d=0$. Fixing $d$ instead gives an affine equation on $t$ whose solution set is empty or a translate of the corresponding kernel for $L=0$. This proves `collision_sum` and `collision_max`.

## Where integrality improves the entropy bound

If $3E\le 5D$, entropy alone guarantees $3D/5$. The stronger $2D/3$ follows from the following inequality for integers $m\ge1$ and $b,j\ge0$.

$$
\frac{3^{-b}}{m}\ \ge\ 3^{-j}\left(\frac{3-m}{2}-\frac23(b-j)\right).
$$

For $b\ge j$ use $(3-m)/2\le1/m$ and the supporting line of slope $-2/3$ at zero for $3^{-u}$ on the nonnegative integers. The first inequality fails at $m=3/2$. For $v=j-b\ge1$ complete the square in $m$ and use $(9+4v)^2\le72\cdot3^v$, which follows by induction from $v=1$.

Apply this pointwise with $b_x=\nu_x(p)$. For $s=\deg p$ the [multiplicity bound](../tensor) gives $3\sum b_x\le Ds$. Therefore
$$
\sum_x\frac{3^{-b_x}}{m_x}
\ge D3^{-j}\left(\frac23-\frac23(s/3-j)\right).
$$
Choose $j$ nearest to $s/3$. At $s=3h,3h+1,3h+2$ the three bounds divided by $D3^{-h}$ are $2/3,4/9,8/27$. Since $3^{-h}\ge (2/3)^{3h}$ this proves the claim. See `price_point`, `price_sum` and `sparse`.

## The minor condition

Let $p$ be a nonzero constant-coefficient linear combination of the $(k-d)$-rowed minors of $J$. The desired support is $3^{k-d}(2/3)^{\deg p}$. At every $x$,
$$
|\ker J(x)|\le 3^{d+\nu_x(p)}.
$$

To see this, express the minors using determinants with $d$ rows replaced by constant vectors. Some determinant contributes to a lowest-order nonzero coefficient at $x$. Its nullity is bounded by the order of that coefficient, by the [determinant order theorem](../blocks). Restoring the original rows can increase nullity by at most $d$. See `compare_rows`, `kernel_order` and `kernel_bound`.

* If $p$ is constant then $E\le D3^d$. The collision bound gives exactly the desired support.
* If $d=0$ and $\deg p=1$ then $\nu_x(p)\le1$, so $3^{\nu_x(p)}=1+2\nu_x(p)$. Summing gives $3E\le5D$. The integral estimate just proved supplies the claim.
* When $2E\le9D$ all positive degrees with $d\ge1$ are automatic since they ask for at most $2D/9$. This leaves just the full determinant, whose span is a line or zero. The theorem `reduction` packages the implication.

## A triangular split

Suppose there is a proper nonzero input subspace $K$ with
$$
\dim\big(LK+\operatorname{span}\{H(u,v)+H(v,u): u\in K,\ v\in V\}\big)\le\dim K.
$$
Extend this output space to a subspace $W$ of dimension $\dim K$. Choose complements to $K$ and $W$. Write the input as $(x,t)$ with $t\in K$. The output modulo $W$ depends only on $x$, since the displayed span contains $2H(t,t)$. The rest, up to an offset depending on $x$, is $(C+A(x))t+Q(t)$ for linear $A$.

The Jacobian is block triangular. Its determinant is the product of the old determinant $R(x)$ and the new diagonal determinant $P(x,t)$. If this product is nonzero and both smaller dimensions satisfy the minor condition, the map supports
$$
3^{\dim V}(2/3)^{\deg R+\deg P}.
$$
In particular this answers the full determinant test including when its value at zero vanishes. The two degrees sum to the degree of the product.

The key is to retain the actual degree. The [Taylor coefficient argument](../minors) in `weighted` and `extend` takes any old support $a$ to $a\,3^{\dim K}(2/3)^{\deg P}$. Apply it with $a=3^{\dim(V/K)}(2/3)^{\deg R}$. The theorem `triangular` takes the two diagonal blocks and the indicated decoding properties as inputs. Choosing complements and identifying their product with the full determinant is ordinary linear algebra outside that theorem.

The minor condition in dimensions one and two also follows from [dimension three](../minors). Pad the input and output by unused coordinates. The old minors occur unchanged, and summing the weights over the unused coordinates proves the original bound by using tests independent of those coordinates.

## Exhaustive test on four trits

There are $3^{56}$ choices of the 40 homogeneous quadratic and 16 linear coefficients. Output constants do not affect the problem. The following calculations use ordinary integers, ternary field arithmetic and exact fractions.

### Covering the homogeneous parts

The four quadratic outputs span an $r$-dimensional subspace of the ten-dimensional space of quadrics. By changing the output basis, use a basis of this subspace in the first $r$ rows and zero elsewhere. Changes on either side preserve the minor spans by expansion of determinants of products. Invertible affine substitutions preserve total degree and order by applying the substitution and its inverse. Weights move with the inputs.

[cover.cpp](cover.cpp) starts with the zero space. If the preceding list covers dimension $r-1$, extend each entry by every projective point of the quotient by that entry. This covers dimension $r$ since any space of dimension $r$ contains a hyperplane. Each point has a unique representative with zero pivot coordinates and last nonzero coordinate one.

The program merges extensions using substitutions preserving their base, or by changing the last generator of the base and using a previously recorded substitution. For each extension, including at the final level, it checks that the computed transformation is invertible, that it maps the given generators into the proposed representative, and that it is actually a substitution of four linear forms. For the last check it recovers the forms from the images of their squares, fixes their relative signs using mixed products, then checks all ten products. The deduction needs only coverage. A duplicate representative would cost time without affecting the proof.

| $r$ | Subspaces before substitutions | Extensions examined | Cover size |
|---:|---:|---:|---:|
| 0 | 1 | — | 1 |
| 1 | 29,524 | 29,524 | 6 |
| 2 | 72,636,421 | 59,046 | 62 |
| 3 | 18,326,727,760 | 203,360 | 2,161 |
| 4 | 500,777,836,042 | 2,361,973 | 44,640 |

The second column is computed by counting ordered independent $r$-tuples in dimension ten and dividing by the number of ordered bases in dimension $r$.

### Covering the linear parts

[cases.cpp](cases.cpp) first tests the homogeneous part $Q$. If its derivative is invertible somewhere, the top part of the full determinant is nonzero and the degree remains four for every $L$. If also $E(Q)\le364$, the inequality $E(L+Q)\le E(Q)$ guarantees support $81^2/364>18$, sufficient for every positive degree requirement, including the full determinant which asks for 16. The constant case follows from `constant_minor`. This leaves 254 of the 44,640 entries at $r=4$.

For each remaining entry, put the bottom $4-r$ linear rows into reduced row echelon form, allowing zero rows. The top rows can be changed by adding linear combinations of those bottom rows and by translating the inputs. Translation by $u$ adds $J_Q(u)$ to the linear part, apart from an irrelevant output constant. These changes span a subspace of the $4r$ entries. Enumerate the complement supported on its nonpivot positions.

The same collision cutoff is used for individual maps with a nonzero top determinant. Otherwise compute the [integral order bound](../tensor) with reciprocal fibre weights. Allocate 27 units per degree, each time dividing a largest current weight by three. Once all weights lie within a factor of three, 81 further units divide all weights by three up to ties. The normalized price then grows by $9/8$ every three degrees, so only three residues remain to check. The program uses a common denominator with checked products. [checks.py](checks.py) repeats the calculation using rational numbers for all 44,478 profiles sent to this step.

| $r$ | Linear cases visited | Sent to smaller minor test | Sent to triangular test |
|---:|---:|---:|---:|
| 0 | 212 | 171 | 0 |
| 1 | 2,498 | 877 | 0 |
| 2 | 80,280 | 9,990 | 0 |
| 3 | 36,568,341 | 48,037 | 0 |
| 4 | 150,929,244 | 1,431 | 596 |

### The two remaining tests

**Full determinant.** If $r<4$, a zero output row makes the determinant vanish. Otherwise a nonzero pure linear output gives a triangular split by taking its kernel in the input and the corresponding coordinate hyperplane in the output.

At $r=4$, test the formal homogeneous quartic by expanding the four rows and collecting equal monomials. A full-rank value of the homogeneous Jacobian already suffices to certify nonvanishing. Evaluation on the ternary grid alone cannot certify that a quartic vanishes, as $x^3 y-xy^3$ illustrates. For each lower homogeneous degree separately, evaluation is injective. The only reductions in degree three are pure cubes, reducing to distinct linear monomials. To obtain degree $s$ terms in $\det(L+J_Q(x))$, use exactly $s$ rows from $J_Q$ and the others from $L$.

The integral order bound falls short in 594 degree-three and two degree-four cases. For every one of these, the Python check finds a line $K$ satisfying the triangular split criterion. This proves the required support via the three-dimensional result.

**Smaller minors.** Positive degree requires at most 18. For the 60,506 cases below that threshold, find the least degree of a nonzero combination as in the [three-dimensional verification](../minors). For a fixed minor size, list vectors of coefficient data across all minors in descending homogeneous degree. A rank increase at degree $s$ means that a combination can vanish in every higher degree and remain nonzero at degree $s$. Values on the grid within each homogeneous piece span the same row space as the coefficients by injectivity. The linear part of a cubic along a direction is recovered from the difference at opposite signs after removing the pure cubic. The quadratic part uses the sum at opposite signs and the constant term.

There is just one exception to the numerical certificate, at minor size three and degree three. Its quadratic outputs are
$$
(x_0^2+2x_0x_1,\ x_1^2,\ (x_2+x_3)^2,\ 0)
$$
with no linear terms. Add the second output to the first, then use $x_0+x_1,x_1,x_2+x_3,x_3$ as coordinates. This is the product of three independent squares and an unused trit, so it supports eight by the [product rule](../tensor) and the uniform allocation of total one on the last trit. The integral order bound rounded down was seven.

## Scope and reproduction

On a [legal flat](../products) in the [OpenGoat problem](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2), a left inverse of the derivative at the centre produces a normalized quadratic on the flat. The layer theorem applies when its product admits the stated chain, irrespective of how earlier variables affect the linear parts of later layers. In particular a smallest failure of the weighted assertion has no nonzero ideal of dimension below five and no nonzero ideal with zero square, by `dimension`. This uses minimality for the weighted assertion. The unrestricted $2^m$ bound remains open here.

The [Lean audit](../../TriangularAudit.lean) covers the general estimates and transfer. It does not certify the C++ or Python programs. To replay from `lean/mettapedia` run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py TriangularAudit MinorAudit
```

From this directory, with NumPy and a C++17 compiler available, run

```sh
set -eo pipefail
python3 -B ../minors/checks.py
g++ -std=c++17 -O3 -Wall -Wextra -pedantic cover.cpp -o cover
g++ -std=c++17 -O3 -Wall -Wextra -pedantic cases.cpp -o cases
./cover | ./cases | python3 -B checks.py
python3 -B ../kernels/export.py triangular > Triangular.lean
```

The Mathlib-only export also passed Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
