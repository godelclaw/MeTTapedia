# How many constants must a computation share?

Suppose a device may choose a different algebraic expression for every input. It can reuse any earlier result as often as it likes. Only the stock of constants outside a ground field $K$ is charged. What does it cost to produce a prescribed family of values?

For a commutative $K$-algebra $R$, a list $g_1,\ldots,g_m$ **supplies** $f$ if every $f(u)$ belongs to $K[g_1,\ldots,g_m]$. This permits arbitrary addition, subtraction, multiplication and field scalars, with unrestricted choice of expression. A lower bound in this model charges the number of shared algebra elements. It says nothing about the time to select the expression, the bit length of a scalar, or the cost of representing an element of $R$.

## Exact cost of a pure second-degree output

Let $D$ be a nonzero commutative $K$-algebra. Work in $R=K+XD[X]$ and ask for the outputs $X^2 f(u)$, where $f(u)\in D$. Define $W=\operatorname{span}_K\{f(u)\}$. For a subspace $V$ of $D$, write $V^2$ for the **linear span** of products of two members of $V$.

**Normal form.** A pool of $m$ constants suffices exactly when some $r\le m$ independent elements $v_1,\ldots,v_r$ and $m-r$ further elements $w_j$ of $D$ satisfy

$$
W\subseteq V^2 + \operatorname{span}_K\{w_j\},
\qquad V=\operatorname{span}_K\{v_i\}.
$$

This is `PureAdvice.characterization`. Equivalently, for finite-dimensional $W$ the minimum is

$$
\min_{\dim V<\infty}
\left(\dim V+\dim((W+V^2)/V^2)\right).
$$

Indeed, the second summand counts the basis elements needed after passing to the quotient. The Lean statement gives the equivalent generating families directly. In particular

$$
\dim W\le m-r+\binom{r+1}{2}\le\binom{m+1}{2}.
$$

The last bound is attained over every field, including characteristic two. Take $D$ polynomial, $v_i=Y_i$ independent variables and require all $Y_iY_j$ for $i\le j$. Distinct monomials are independent.

### Why high powers and reuse cannot help

For $z\in R$, write $c(z),p(z),q(z)$ for the coefficients of $1,X,X^2$. The first lies in $K$. Choose a basis of the $p(g_i)$ from among the supplied elements, with index set $B$. Extend the assignment $p(g_i)\mapsto q(g_i)$ on this basis to a linear map $T:D\to D$. Define $t(z)=q(z)-T(p(z))$. Then

* $t(X^2 y)=y$ for every target.
* $t(g_i)=0$ on $B$.
* $t(zz')=c(z)t(z')+c(z')t(z)+p(z)p(z')$.

Consequently the possible residual terms lie in the span of the $m-|B|$ remaining $t(g_i)$ and the products of the chosen first coefficients. In reverse, take $Xv_i$ and $X^2w_j$ as the pool. Products of two first terms and linear combinations give the required outputs **exactly**, with no higher-degree terms to cancel. This also explains why the finite check can work modulo $X^3$.

## The same vector space can have two costs

Take an $N$-dimensional vector space, $N\ge1$, and request every $X^2 y$. The individual outputs and the linear observations distinguishing them are the same in both rows.

| Multiplication on the coefficient space $D$ | Necessary and sufficient budget |
|---|---|
| Coordinatewise multiplication on $K^N$ | $\binom{m+1}{2}\ge N$ |
| $(a,u)(b,v)=(ab,av+bu)$ on $K\oplus K^{N-1}$ | $m\ge N$ |

In the first case, label the $N$ coordinates by distinct unordered pairs from $m$ names, with repetitions allowed. Let $v_i$ be the indicator of coordinates whose labels contain $i$. For $i\ne j$, the product $v_iv_j$ isolates the coordinate with that label if present. Subtract the known incident pairs from $v_i^2$ to isolate the diagonal label. For $N=6$ the three indicators of the labels $11,12,13,22,23,33$ thus supply all six independent directions.

For the other row, take any scalar reading $\rho$ for which elements of $\ker\rho$ have zero pairwise products. A subspace $V$ inside the kernel has $V^2=0$. Otherwise choose $z\in V$ with $\rho(z)=1$. Expanding $(x-\rho(x)z)(y-\rho(y)z)=0$ shows $V^2\subseteq zV$, hence $\dim V^2\le\dim V$. The normal form forces at least $N$ slots. A basis of second-degree outputs suffices. `AdviceAlgebra.contrast` proves both thresholds, and `no_saving` applies to any target subspace in the second case.

## A general bound for a linear observer

Let $\pi:R\to K$ and $\tau:R\to A$ be linear maps to the field and a vector space. Assume $\pi(1)=1$, $\tau(1)=0$, and $\tau(xyz)=0$ whenever all three factors are in $\ker\pi$. The $m$ generators now support at most

$$
m+\binom{m+1}{2}
$$

independent readings by $\tau$. The assumption is the [same three-factor test](../coherence#a-three-block-test) used for the ordered width lower bound, with two normalizations. Multiplicativity of $\pi$ is unnecessary.

To prove this, take the span $L$ of the readings of the generators and of all their pairwise products. Call $x$ admissible when $\tau(x)$ and every $\tau(g_i x)$ belong to $L$. The element $1$ is admissible. Multiplication by $g_j$ preserves admissibility. For the only new test, $\tau(g_i g_j x)$, expand the vanishing reading of $(g_i-\pi(g_i))(g_j-\pi(g_j))(x-\pi(x))$, identifying scalars with their images in the algebra. Every remaining term is already controlled. The elements whose multiplication preserves admissibility form a subalgebra, so any expression in the generators passes the test.

For sharpness take $\tau$ to read degree two in $X$ and take $g_i=XY_i+X^2 Z_i$ with independent indeterminates. The single and pair readings are $Z_i$ and $Y_iY_j$. Here the generators themselves are requested outputs and have nonzero first coefficient. This accounts for the extra $m$ directions.

## Application to the ordered width example

For [the squarefree table](../coherence) on $n$ positions with $q$ letters, all $q^n$ outputs have independent second coefficients. Any shared pool therefore satisfies

$$
q^n\le\binom{m+1}{2}.
$$

For even $n$ the middle factorization provides a pool of $2q^{n/2}$ constants, one for each possible word on each side. Thus the number of constants is of order $q^{n/2}$ even when the expression can depend on the entire input. At $n=4h$, the ordered width of the same table is exactly $q^h$. These quantities use different units. An edge table of width $w$ can itself contain $q w^2$ ring elements per layer. The constant cost explains a limitation of this example as evidence about more general computation.

The dimension count is related to [graded algebras generated in degree one](https://stacks.math.columbia.edu/tag/00P5) and to [coefficient and evaluation dimension](https://theoryofcomputing.org/articles/v017a010/v017a010.pdf#page=19). The first two positive homogeneous pieces of a free commutative algebra have the displayed dimensions. The normal form additionally optimizes over the actual products allowed in $D$. It gives upper and lower bounds on a shared stock of constants even under arbitrary selection, without imposing a circuit depth or access order. No lower bound on uniform Boolean computation follows.

## Verification

The [Lean modules](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) are organized as follows.

| Chain | Results |
|---|---|
| [ScalarAdvice](../../../ScalarAdviceAudit.lean) · Triple → Closure → Dimension → Words → Degrees → Sharp | General observer bound, pool from a middle cut, optimal examples |
| [PureAdvice](../../../PureAdviceAudit.lean) · Coefficients → Basis → Normalize → Exact → Sharp | `characterization`, `bound`, `words`, `tight` |
| [AdviceAlgebra](../../../AdviceAlgebraAudit.lean) · Flat → Pointwise → Contrast | `no_saving`, `exact_threshold`, `contrast` |

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AdviceAlgebraContrast
lake env python3 -B ../../tools/witness-rigidity/replay.py ScalarAdviceAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py PureAdviceAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py AdviceAlgebraAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/advice/check.py
```

The [independent control](check.py) uses the same four-dimensional space over $\mathbb F_2$ with three multiplications. Modulo $X^3$, remove freely available constants and enumerate all 108,206 subspaces of dimension at most three in the two remaining coefficient vectors, eight bits in total. Close each under multiplication and addition, and intersect with the pure second-degree subspace. Four constants always suffice. Compare the resulting minimum for each of the 67 target subspaces with the minimum in the quotient formula above, computed independently from all first-coefficient subspaces.

| Coefficient algebra | Three-dimensional targets costing two | Three-dimensional targets costing three | Cost of the whole space |
|---|---:|---:|---:|
| Coordinatewise | 10 | 5 | 3 |
| $\mathbb F_2[t]/(t^4)$ | 2 | 13 | 3 |
| Square-zero extension | 0 | 15 | 4 |

For the other target dimensions zero, one and two, the cost equals the dimension under all three multiplications.
