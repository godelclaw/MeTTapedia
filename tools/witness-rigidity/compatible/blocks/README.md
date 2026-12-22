# Counting observations with polynomial multiplicities

An observation of $n$ trits can be followed by an entire block of new ones. The linear map on the new block may depend on the old inputs and may sometimes vanish. A single determinant controls how much information can disappear, even when its kernel changes with the input.

## The counting theorem

All variables take values in $\mathbb F_3$. Start with an observation of no variables. Extend it in either of the following ways. At every step the new output must determine the old output.

* Add one variable. For each fixed old input the three choices must give at least two outputs. The partition into outputs can depend arbitrarily on the old input.
* Add $k$ variables $t$. At each fixed old input $x$, equality of the new outputs for $t,u$ must imply $A(x)t=A(x)u$. Here $A$ is a $k\times k$ polynomial matrix whose determinant is a nonzero **formal** polynomial of total degree at most $k$. In particular this covers $A(x)=I+L(x)$ with $L$ linear. Any offset depending on $x$ is allowed.

**After observing $m$ variables the output takes at least $2^m$ values.** In the second rule there need not be a basis in which the matrices are simultaneously triangular. Both rules can be used repeatedly, in any order. Independent readings $x_i+x_i^2$ attain equality.

### A stronger statement for reuse

For a nonzero polynomial $p$ write $\nu_x(p)$ for its order at $x$, the least degree of a nonzero term in $p(x+Z)$. With $f$ the observation, every test of total degree $d$ satisfies

$$
\boxed{\displaystyle
\sum_{y\in\operatorname{im} f}\ \max_{f(x)=y} 3^{-\nu_x(p)}
\ \ge\ 2^m (2/3)^d.}
$$

The count uses $p=1$. The theorem also gives a way to reason about exceptional inputs in later computations. An observation can incur a large loss on the zero set of an earlier test, but repeated losses require multiplicity. For example $X^3-X$ vanishes on the whole field. Each of its three zeros has order one and still contributes positive weight.

The general block rule only requires a nonzero polynomial $r$ in the old variables, of degree at most $k$, such that for each fixed $x$ **each fibre on the new variables** has size at most $3^{\nu_x(r)}$. This includes nonlinear readings. For the matrix rule take $r=\det A$. At a point where $A(x)$ has rank $b$, use constant invertible row and column transformations to put $A(x)$ in rank normal form. In the translated matrix the last $k-b$ columns have zero constant term. Each determinant term therefore has degree at least $k-b$ in the translated variables, and the fibre size is at most $3^{k-b}$.

## Why the weights compose

The proof uses the polynomial multiplicity method, in particular the leading coefficient argument of [Dvir, Kopparty, Saraf and Sudan](https://arxiv.org/abs/0901.2529). The feature needed here is a bound on a sum of **maxima over observation fibres**, with an exponential weight. Different restrictions may use different representatives of one old output.

**One trit.** Let $a_0,a_1,a_2$ be nonnegative integers of sum $s$. In any partition of the three points into $b$ classes, the sum of the class maxima of $3^{-a_i}$ is at least $b(2/3)^s$.

If every $a_i$ is positive, subtract one from all of them and use $1/3\ge(2/3)^3$. Otherwise a class contributes one. This suffices for $s\ge3$ since $b\le3$. For $s=0,1,2$ use the larger of $1$ and $b-2s/3$, since a single unit of multiplicity costs at most $2/3$. For any nonzero univariate polynomial of degree $h$, the sum of its root multiplicities is at most $h$. The same inequality thus holds with $(2/3)^h$.

**Removing a variable.** Write $p(x,t)$ with head degree $h$ in $t$ and leading coefficient $q(x)$. Fix $x$ and take a nonzero term $Z^e$ of $q(x+Z)$ of least degree $a$. The coefficient of $Z^e$ in $p(x+Z,t)$ is a univariate polynomial $u(t)$ of degree $h$. At each $i$ we have

$$
\nu_{(x,i)}(p) \le a+\nu_i(u).
$$

Consequently the weighted sum of the new labels above this particular $x$ is at least $b(2/3)^h\,3^{-\nu_x(q)}$. For each old label we may choose the best such $x$, since distinct old labels have disjoint refinements. Now use the inductive statement for $q$, with $\deg q+h\le d$. This proves the one-variable rule.

**Removing a block.** Apply the previous coefficient step $k$ times with all three inputs distinct, before identifying outputs. This produces a single nonzero polynomial $q$ and an integer $s$ with $\deg q+s\le d$ such that at every $x$

$$
\sum_t 3^{-\nu_{(x,t)}(p)}
\ \ge\ 3^k (2/3)^s 3^{-\nu_x(q)}.
$$

Passing to maxima over the actual new outputs costs at most the largest fibre size $3^{\nu_x(r)}$. The remaining weight on $x$ is therefore at least $3^k (2/3)^s 3^{-\nu_x(qr)}$. Apply the previous observation's inequality to $qr$, then use $\deg(qr)+s\le d+k$ and $3^k(2/3)^k=2^k$. This proves the block rule. The Lean proof quantifies over all weights dominating each nonzero Taylor term. That avoids choosing least terms or canonical representatives.

## Quadratics and the ternary separation question

Let $B$ be a commutative bilinear product on $V$ and $f(x)=x+B(x,x)$. Suppose $V$ has a descending chain of ideals to zero. For each consecutive pair $K\supset T$ require either

* $\dim(K/T)=1$, or
* $K^2\subseteq T$, with **no dimension restriction**.

Then $|f(V)|\ge 2^{\dim V}$. Indeed use linear coordinates for each successive quotient. When $K^2\subseteq T$, the new reading, projected to the quotient coordinates, is affine in the new variables with linear part $I+L(x)$. The cross products with older coordinates give $L$. When a one-dimensional step has nonzero square, the reading is a nonconstant quadratic on every parallel line. Either way the weighted theorem applies.

For example, the normalized quadratic

$$
(x,s,t)\longmapsto(x+x^2,\ s-xt,\ t+xs)
$$

has the square-zero ideal $x=0$. Its action involves the matrix taking $(s,t)$ to $(-t,s)$, which has no invariant ternary line. This algebra has no invariant line at all. Any line outside the plane would have to contain the entire plane by multiplication with it. The product is also nonassociative, as multiplication by the first basis vector on the plane fails to be idempotent although that vector squares to itself. This separates the test from [serial observations](../flags), [independent squares in a plane](../planes) and [associative multiplication](../products). The map has 18 values.

Apply this to a [normalized legal flat](../products) in the [OpenGoat problem](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2). If one projected product admits such a chain, the legal image has at least $2^m$ elements on an $m$-dimensional flat. The result requires a chain or an independent proof of the weighted inequality for an initial observation. A bare size bound on a smaller quotient does not supply that inequality. The unconditional bound remains [the polar kernel bound](../kernels).

## Checks

[checks.py](checks.py) enumerates all $A(x)=I+\sum_i x_i M_i$ with $2\times2$ ternary matrices and $n=1,2,3$ old trits. For fixed $x$ give the terminal block weight $3^{\operatorname{rank} A(x)}$. The first count works backwards, replacing each triple by its minimum plus its maximum, the smallest sum of class maxima over nonconstant scalar readings. This permits any earlier partitions. The second count uses $x_i+x_i^2$ as the earlier readings and takes a maximum over each resulting fibre. Both counts ignore possible extra outputs from different representatives. The line test checks all four projective directions.

| Old trits | Common invariant line | Pencils | Minimum by successive choices | Minimum with fixed readings | Target |
|---:|:---:|---:|---:|---:|---:|
| 1 | Yes | 63 | 10 | 10 | 8 |
| 1 | No | 18 | 18 | 18 | 8 |
| 2 | Yes | 2,457 | 16 | 16 | 16 |
| 2 | No | 4,104 | 24 | 24 | 16 |
| 3 | Yes | 74,439 | 32 | 32 | 32 |
| 3 | No | 457,002 | 46 | 46 | 32 |

The observed extra cost without a common line is a finite check only. The determinant theorem proves the target column in every dimension.

## Lean verification

The [audit](../../JetAudit.lean) lists the declarations in `Mettapedia.Combinatorics.WitnessRigidity.Jet`. The main entries are `scalar_test`, `tail_bound`, `block`, `Wide.trit`, `Wide.batch`, `det_order`, `Wide.pencil`, `Layers.sharp` and `flat`.

From `lean/mettapedia` run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py JetAudit
```

From this directory the finite checks need NumPy. The proof export uses the standard library and also passed Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
python3 -B checks.py
python3 -B ../kernels/export.py blocks > Blocks.lean
```
