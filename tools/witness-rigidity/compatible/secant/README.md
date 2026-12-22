# Collision bounds for simultaneous polynomial tests

Let $f$ be any observation of $n$ ternary inputs, with any output set. Put $D=3^n$, $m_x=|f^{-1}(f(x))|$ and $E=\sum_x m_x$. Thus $E$ counts ordered pairs with equal readings, including equal inputs.

**For every integer $h\ge1$, the observation supports**
$$
A_h=\frac{(2h+1)D-E}{h(h+1)}.
$$
This means that nonnegative rational weights of total at most one at each output satisfy
$$
\sum_x\mu(x)3^{-\nu_x(p)}\ge A_h(2/3)^{\deg p}
$$
simultaneously for all nonzero formal polynomials $p$. Here $\nu_x$ is the order of vanishing. In the optimal interval $hD\le E\le(h+1)D$ the weights are $1/m_x$.

For a concrete use, if a system records $D$ inputs and a collision count $E$, a single integer division gives $h=\lfloor E/D\rfloor$. This choice maximizes the bound. If every nonempty fibre has one of the two sizes $h,h+1$, it certifies the **entire** output count even under [mixtures of tests](../tensor). A constant test attains the matching upper bound. The same calculation can be used again after taking an independent product.

## Relation to the classical count

The ordinary image-size bound is the [Dawson–Sankoff inequality](https://doi.org/10.1090/S0002-9939-1967-0211424-0) applied to the singleton events $\{f(x)\}$, using counting measure. The first binomial moment is $D$ and the second is $(E-D)/2$. Equivalently, on positive integers $m$ the straight line through the two consecutive values $1/h,1/(h+1)$ lies below $1/m$. Summing this inequality over $m_x$ gives $|\operatorname{im} f|\ge A_h$.

On $hD\le E\le(h+1)D$ the improvement over $D^2/E$ is
$$
A_h-D^2/E=\frac{(E-hD)((h+1)D-E)}{h(h+1)E}.
$$
Outside the interval the right side is nonpositive. This proves the maximization claim and explains the role of integrality.

The additional step here is to keep the same estimate under all polynomial tests, where a new variable, the order at each input, can be correlated with the fibre size. The proof actually permits every array of nonnegative integer orders with the correct sum bound.

## A supporting plane

Take integers $m\ge1$ and $b,j\ge0$, with $\max(h,4/3)\le c\le h+1$. The pointwise inequality is

$$
h(h+1)\frac{3^{-b}}m\ge 3^{-j}\big(2h+1-m-c(b-j)\big).
$$

At $b=j$ this is the consecutive reciprocal inequality. For $b-j=1$ the required inequality is $3m(2h+1-m-c)\le h(h+1)$. For $h\ge3$ use $m(h+1-m)\le(h+1)^2/4$. For $h=1,2$ integrality of $m$ gives the result, with $c\ge4/3$ needed for $h=1$. At $b-j\ge2$ the right side is nonpositive.

For $v=j-b\ge1$ it suffices to show
$$
m(2h+1-m+(h+1)v)\le h(h+1)3^v.
$$
At $v=1$ complete the square for $h\ge2$ and check $m(5-m)\le6$ for $h=1$. For $v\ge2$ use $(2h+1+(h+1)v)^2\le4h(h+1)3^v$, by induction starting at two. These steps are `adjacent`, `one_right`, `one_left`, `far_left` and `price_at`.

Set $b_x=\nu_x(p)$ and $s=\deg p$. The [multiplicity bound](../tensor) gives $3\sum b_x\le Ds$. Summing the plane gives
$$
\sum_x 3^{-b_x}/m_x\ \ge\ 3^{-j}\left(A_h - \frac{cD}{h(h+1)}(s/3-j)\right).
$$

Write $s=3q+r$ and suppose $hD\le E\le(h+1)D$, so $D/(h+1)\le A_h\le D/h$.

* For $r=0$, take $j=q$.
* For $r=1$ and $h\ge2$, take $j=q,c=h$. The loss in parentheses is at most $A_h/3$.
* For $r=1,h=1$, average the two normalized estimates at $(h,c)=(1,4/3)$ and $(2,2)$ with $j=q$. The result is exactly $3^{-q}(2/3)A_1$.
* For $r=2$, take $j=q+1,c=h+1$. The gain in parentheses is at least $A_h/3$, giving $3^{-q}(4/9)A_h$.

Now $3^{-q}\ge(2/3)^{3q}$. Outside the interval the [entropy estimate](../triangular) suffices for positive $A_h$, and nonpositive values are automatic. The Lean results are `between`, `certify`, `from_count` and `sharp`.

## Quadratic consequence in all dimensions

Let $g(t)=Lt+H(t,t)$ have $n$ outputs, with Jacobian $J(t)=L+H(t,-)+H(-,t)$. **If every $J(t)$ has kernel size at most three, the complete [minor condition](../minors) holds.** This includes singular matrices and arbitrary linear terms. When applying the [transfer rule](../triangular) in layers, check the hypothesis for every fixed earlier input.

Indeed $E=\sum_t|\ker J(t)|\le3D$, so the [reduction](../triangular) leaves just the case of a nonzero formal determinant $p$ of degree at least two. Degrees at least three require at most $8D/27$, covered by $D^2/E$. At degree two, $|\ker J(t)|\le 1+2\nu_t(p)$ since a singular matrix contributes at most three. Summation gives $3E\le7D$. The bound at $h=2$ now gives
$$
(5D-E)/6\ \ge\ 4D/9,
$$
exactly the required amount. At the endpoint the unrounded estimate gives only $3D/7$. See `Small.quadratic` and `Small.good`. The unrestricted [OpenGoat question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2) allows larger kernels.

## Independent finite checks

[checks.py](checks.py) minimizes the contribution of the equal shares over all orders satisfying the sum constraint, using [successive marginal losses](../triangular). It enumerates profiles, counting each unordered partition once.

| Inputs | Profiles | Strict improvement on $D^2/E$ | Exact output count | Relaxed minimum below count |
|---:|---:|---:|---:|---:|
| 3 | 3 | 1 | 3 | 0 |
| 9 | 30 | 25 | 9 | 14 |
| 27 | 3,010 | 2,892 | 27 | 2,606 |

The last column concerns the order relaxation. For example, on nine inputs with six singleton fibres and one triple, the estimate gives six, the relaxed minimum is $27/4$, and the count is seven. The profile alone does not say which orders a polynomial realizes.

All the theorems above are in Lean. The check is independent. From `lean/mettapedia` run the [audit](../../SecantAudit.lean) with

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py SecantAudit
```

From this directory run

```sh
python3 -B checks.py
python3 -B ../kernels/export.py secant > Secant.lean
```

The Mathlib-only export passed Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
