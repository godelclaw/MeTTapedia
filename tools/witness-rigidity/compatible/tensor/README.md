# Polynomial tests on independent observations

An input $x$ gives a public value $f(x)$. A later step may need several distinguishable outcomes for that same input. It can reuse names across inputs provided each name still determines the public value. **For demands specified by polynomial tests, the optimal normalized number of names multiplies under independent products.** This includes tests that mix variables from both observations.

The theorem also strengthens a counting rule for [quadratic maps](../mass). It lets an arbitrary block use a proof about actual polynomials even when a bound using just their total orders fails.

## From tests to integer counts

Let $x\in\mathbb F_3^n$. For a nonzero formal polynomial $p$ write $\nu_x(p)$ for its order at $x$. A trial is a finite nonempty family of nonzero polynomials $p_i$ with positive rational weights $u_i$. Its cost and its demand at $x$ are

$$
C=\sum_i u_i(2/3)^{\deg p_i},\qquad
L(x)=\sum_i u_i3^{-\nu_x(p_i)}.
$$

At scale $D$ a positive integer, input $x$ requires exactly $DL(x)/C$ distinct names. Choose $D$ to clear all denominators. A name shared by $x,x'$ requires $f(x)=f(x')$. Within a public value reuse names by taking initial segments. Consequently the smallest total number divided by $D$ is

$$
\frac{1}{C}\sum_{y\in\operatorname{im} f}\max_{f(x)=y}L(x).
$$

Write $B(f,a)$ if some trial achieves at most $a$. Equivalently there is a nonnegative rational function $w$ on outputs with $L(x)\le w(f(x))$ and $\sum_{y\in\operatorname{im} f}w(y)\le aC$. Clear the denominators of both $w/C$ and $L/C$ to realize these bounds with integer counts. Conversely any finite allocation gives a suitable $w$ by counting names that decode to each output. This correspondence is proved by `Slots.bound` and `Bound.slots`. The test $p=1$ gives $B(f,|\operatorname{im}f|)$.

Call $a$ a guaranteed lower bound if every trial costs at least $a$ in normalized names. A sufficient certificate is the [shared distribution](../mass) inequality with constant $a$. Indeed a single allocation of at most one unit per public output can be used on all tests and the results summed. This is weak duality. The product theorem does not require the existence of an optimal allocation or trial.

## The exact product law

For independent observations $f(x),g(t)$ and every rational $c$,

$$
B(f\times g,c)
\quad\Longleftrightarrow\quad
\exists a,b\quad B(f,a),\ B(g,b),\ ab\le c.
$$

In particular the infima multiply. The result holds at the level of achievable bounds, including endpoints. One implication uses product trials $p_i(x)q_j(t)$ with weights $u_i v_j$ and the product of the two functions on outputs.

The other implication holds for **conditional observations**. Suppose $h(x,t)$ determines $f(x)$ via a map $\pi$. Given a trial witnessing $B(h,c)$ there are an $x$ and bounds $a,b$ with

$$
B(f,a),\qquad B(h(x,-),b),\qquad ab\le c.
$$

It follows that any lower bound on $f$ multiplies with a lower bound common to all the conditional observations. With $h=f\times g$ all these observations differ from $g$ only by relabelling.

### Retain the polynomial

For $p(x,t)\ne0$ take a coefficient $q(x)\ne0$ of a monomial of maximal **total** degree $s$ in $t$. Then $\deg q+s\le\deg p$. At a fixed $x$, take one monomial of degree $\nu_x(q)$ with nonzero coefficient in $q(x+Z)$. Its coefficient in $p(x+Z,t)$ is a nonzero polynomial $r_x(t)$ of degree at most $s$. Translating the two groups of variables in either order gives

$$
\nu_{(x,t)}(p)\le\nu_x(q)+\nu_t(r_x).
$$

This is a block form of the leading coefficient argument in the [method of multiplicities](https://arxiv.org/abs/0901.2529). Keeping $r_x$ allows the conditional observation to use its entire test inequality. The [order budget](../mass) alone discards its geometry.

For a fixed distribution certificate the same elimination shows that if the new allocation at $x$ supports constant $b(x)$ and the old allocation multiplied by $b(x)$ supports $a$, their conditional product supports $a$. With $a=2^{n+k}$ this gives a composition theorem for $n$ old and $k$ new trits, including input-dependent refinements.

### Factor a mixed trial

Apply elimination to each $p_i$, obtaining $q_i,s_i,r_{i,x}$. Use $q_i$ with weights $u_i(2/3)^{s_i}$ for the old trial. Its cost $C_0$ is at least the original cost $C$. Write $L_0$ for its demand.

At $x$ use $r_{i,x}$ with weights $u_i3^{-\nu_x(q_i)}$. Its cost is at least $L_0(x)$ and its demand at $t$ is at most the original demand at $(x,t)$. With $w$ witnessing the original bound define

$$
W(y)=\sum_{z\in\operatorname{im} h:\,\pi(z)=y} w(z),
\qquad b=\min_x\frac{W(f(x))}{L_0(x)}.
$$

Every denominator and every numerator in that minimum is positive. At a minimizer the conditional trial witnesses the bound $b$. On the old outputs $W/b$ dominates $L_0$. Taking $a=\sum_y W(y)/(bC_0)$ gives $ab\le c$, as claimed. This argument makes the dependence on the old input explicit.

## Three ternary variables

**Computer-assisted consequence.** Every $x\mapsto x+Q(x)$ on three trits, with $Q$ homogeneous quadratic, admits the fixed allocation $1/|f^{-1}(f(x))|$ for constant eight. The finite enumeration is outside the Lean kernel. The general theorems about composition and sufficient bounds are checked in Lean.

1. For a profile of nonempty fibre sizes $m_j$ use weights $\mu(x)=1/m_j$ inside the corresponding fibre. If the output under uniform inputs has entropy at least $\log a$, these weights support constant $a$. Indeed with $D=3^n$ the hypothesis is $\sum_j m_j\log m_j\le D\log(D/a)$. The arithmetic-geometric mean inequality applied to $\mu(x)3^{-\nu_x(p)}$ now suffices, since $3\sum_x\nu_x(p)\le D\deg p$ and $3^{-1/3}\ge 2/3$. With at least 16 values in dimension three the worst product $\prod_j m_j^{m_j}$ is at most $12^{12}\le(27/8)^{27}$ by convexity.
2. Below 16 values enumerate the fibre profiles and minimize against **all** arrays of nonnegative integers $b_x$ with $\sum b_x\le 9s$, over all degrees $s$. Minimize $\sum_x\mu(x)3^{-b_x}(3/2)^s$ using the [marginal loss argument](../mass), taking nine steps per degree. There are 132 profiles among these 39,114,270 maps. The entropy threshold misses 18,720 maps, and the order test misses only 1,872.
3. For each of those 1,872 exceptional maps the enumerator checks for three nonzero pairwise orthogonal idempotents of the product obtained by polarizing $Q$ and dividing by two. They are independent by multiplying a relation by each idempotent. In that basis the map is three independent copies of $z\mapsto z+z^2$. The [scalar allocation](../mass) and the product rule give exactly the reciprocal fibre weights. Invertible linear changes of variables preserve degree and order by substitution in both directions. The classification check and this application of the change of variables are mathematical steps outside the Lean replay.

| Values | Maps | Least return using just total order |
|---:|---:|---:|
| 8 | 7,488 | 89/12 |
| 9 | 33,696 | 17/2 |
| 10 | 120,978 | 9 |
| 11 | 445,068 | 10 |
| 12 | 1,244,880 | 31/3 |
| 13 | 4,054,752 | 23/2 |
| 14 | 8,949,096 | 12 |
| 15 | 24,258,312 | 53/4 |

The failing profile is $(1,2,2,2,4,4,4,8)$. At degree one the relaxed constraint can spend a unit on the singleton, on the six points of weight $1/2$, and on two points of weight $1/4$. That would remove only $(2/3)(1+3+1/2)=3$ from eight. The actual worst case spends **two** units on the singleton, six on the points of weight $1/2$ and one on a point of weight $1/4$. It leaves $(8-(2/3)(1+3+1/3+1/4))(3/2)=89/12$. No nonzero affine polynomial has order two at a point. This is a concrete loss from forgetting the polynomial.

**Application.** One can append a block of three trits whenever, at each fixed earlier input, the new output determines a quadratic on those trits with an invertible derivative somewhere. Translate the regular point to zero, subtract the constant and apply the inverse derivative to normalize. Translation preserves order and degree as well. In particular a three-dimensional initial quotient can precede the [chain of plane and square-zero layers](../mass) on a normalized legal flat in the [OpenGoat problem](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2). General three-dimensional layers can have singular derivatives everywhere at some earlier inputs. The result leaves those layers open.

## Verification

The [Lean audit](../../TensorCapacityAudit.lean) names the results. From `lean/mettapedia` run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py TensorCapacityAudit
```

From this directory the following reproduce the independent finite check and generate the Mathlib-only proof. The export also passed Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
g++ -std=c++17 -O3 ../kernels/three.cpp -o three
./three --profiles | python3 -B checks.py
python3 -B ../kernels/export.py tensor > Tensor.lean
```
