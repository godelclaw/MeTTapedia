# One distribution for every polynomial test

The [multiplicity bound](../blocks) lets a different input represent each output for each test. A stronger statement lets several tests share the same representatives, with fractions allowed. This makes an averaging argument possible and gives a sharp bound for **arbitrary two-dimensional layers** in a ternary quadratic map.

## Statement

For a map $f:\mathbb F_3^n\to Y$, seek fixed weights $\mu(x)\ge0$ with

$$
\sum_{x:f(x)=y}\mu(x)\le 1\quad(y\in Y),\qquad
\sum_x \mu(x)\,3^{-\nu_x(p)}\ge 2^n(2/3)^{\deg p}\quad(0\ne p).
$$

Tests are formal polynomials. The order $\nu_x(p)$ is the least total degree in the expansion about $x$. Taking $p=1$ gives $|\operatorname{im} f|\ge 2^n$. The distinction between a separate representative and a shared distribution already matters on a merged pair of inputs $0,1$. For the tests $X,X-1$ the sums of the separate maxima give $2$, while the maximum of the sum is $4/3$.

Start with zero variables. At each step observe $g(x,t)$, from which the previous output $f(x)$ can be recovered. The weights exist after any sequence of these operations.

* Add one trit with at least two distinguishable values at every fixed $x$.
* Add $k$ trits. For a nonzero polynomial $r$ in $x$ of degree at most $k$, require each fibre at fixed $x$ to have size at most $3^{\nu_x(r)}$. In particular the reading may determine $(I+D(x))t$ for linear $D$ by using $r=\det(I+D)$.
* Add two trits. At fixed $x$ require that equal readings give equal values of
  $$(I+D(x))t+H(t,t),$$
  where $D$ is linear and $H$ is any fixed symmetric bilinear map from the plane into itself.

The third rule allows arbitrary coupling of the two new coordinates. In all three rules additional distinctions are harmless. The estimate is sharp by taking the scalar reading $z+z^2$ repeatedly.

## Composition

The leading coefficient argument in the [method of multiplicities](https://arxiv.org/abs/0901.2529) gives a useful form of the elimination step. On removing $k$ variables from a nonzero test $p(x,t)$ there are a single nonzero $q(x)$ and an integer $s\ge0$, with $\deg q+s\le\deg p$, such that at **each** $x$ there are nonnegative integers $b_t$ satisfying

$$
\nu_{(x,t)}(p)\le\nu_x(q)+b_t,\qquad 3\sum_t b_t\le 3^k s.
$$

For one variable use a least Taylor term of the leading coefficient and bound the sum of multiplicities of the resulting univariate polynomial by its degree. Iterate, adding the successive degree losses. The proof in `residual` retains the integral orders.

For each $x$ fix weights $\lambda_x(t)$ obeying the unit budget on each new output at this $x$. A local guarantee $C(x)$ means that for every $s,b$ satisfying the sum constraint,

$$
\sum_t \lambda_x(t)\,3^{-b_t}\ge C(x)(2/3)^s.
$$

Use $\mu(x)\lambda_x(t)$ for the new weights. Each new output determines one old output, so its total allocation is at most one. Elimination reduces the test bound to showing that $\mu C$ supports the old tests with constant $2^{n+k}$. This works immediately for $C=2^k$. For $C=3^k3^{-\nu_x(r)}$ apply the old inequality to $qr$, using additivity of order and the degree bound on $r$. Uniform weights $3^{-\nu_x(r)}$ on the new variables suffice in the second rule.

### Local estimates

A useful sufficient condition for $C=3^k m$ is

$$
m/2\le\lambda_t\le 3m/2,\qquad \sum_t\lambda_t\ge 3^k m.
$$

Write $s=3j+r$ with $0\le r<3$. The discrete exponential is convex. For $2\lambda_t/9\le h\le2\lambda_t$ and $c_t\le\min(\lambda_t,\lambda_t/3+h)$ one has
$\lambda_t3^{j-b_t}\ge c_t-h(b_t-j)$
by checking the two adjacent values $j,j+1$ and the slopes on either side. Use $h=m,c_t=\lambda_t$ for $r=0,1$ and $h=m/3,c_t=(\lambda_t+m)/3$ for $r=2$. Sum and use $3^{-j}\ge(2/3)^{3j}$. Equal shares within each fibre now give a guarantee of two on a nonconstant trit and six on a plane with at least six values and no fibre larger than three.

A second estimate gives four on a plane when four points have weight $1/2$, the rest have weights in $[1/4,1]$, and the total is at least four. With $e_t$ the indicator of the four special points, use $h=1/3,c_t=(5\lambda_t+1+e_t)/9$ for $r=0,1$ and $h=2/9,c_t=(11\lambda_t+4+e_t)/27$ for $r=2$. For $s=0$ use the total directly. When $r=0,j>0$, use $3^{-j}/(2/3)^{3j}\ge9/8$.

## Why every plane works

Write $L=I+D(x)$, and consider the span of $H(t,t)$.

* **Zero span.** Use the determinant rule.
* **Full plane.** Choose a basis $u,v$ with $H(v,v),H(u,v)$ independent. Such a basis exists by the [plane argument](../planes). Project away $H(v,v)$ while reading $H(u,v)$ as one. In coordinates $su+tv$ the scalar reading is $a(s)+t(r-s)$. Its three levels have sizes $5,2,2$. The full output splits the level of size five because the exceptional line has a nonzero square term. Keep both pairs intact, split the five according to the full output, and use equal shares. The second local estimate gives four.
* **A line spanned by $e$ with $H(e,-)\ne0$.** Choose a complementary $u$, orthogonal to $e$ if $H(e,e)\ne0$. Let $p(e)=0,p(u)=1$ and $d=p(Lu)$. If $d\ne0$, the scalar projection splits the plane into three rows parallel to $v=e-p(Le)u/d$. Either $H(v,v)\ne0$ and each row gives at least two outputs, or $H(u,v)\ne0$ and at least two rows are injective. This gives six. If $d=0$, a direction with nonzero square still gives two by averaging over three parallel lines. Thus $C=6$ for $d\ne0$ and $C=2$ otherwise. Multiplying an old test by the affine polynomial $d$ pays for this choice since $d(0)=1$.
* **A line with $H(e,-)=0$.** Choose coordinates so the output has the form
  $$(a s+b t+t^2,\ c s+d t),$$
  where $a,b,c,d$ depend affinely on $x$ and $a(0)=d(0)=1,c(0)=0$. This is where common weights help.

Define $\phi(0)=1/3$, $\phi(1)=\phi(-1)=1$ and

$$P(a,c)=\sum_{j\in\mathbb F_3}\phi(a+jc).$$

Each affine test $a+jc$ is one at the origin. Multiplying any old test by it costs at most one degree. Summing the resulting three lower bounds shows that multiplying the weights by $P(a,c)$ doubles the guaranteed constant. Repeat with $P(d,c)$. We therefore need $C=P(a,c)P(d,c)$.

For $c=0$, each factor is three or one according as its first argument is nonzero or zero. Every fibre has size at most $9/C$ by first reading $dt$ and then $as$ whenever possible. Use uniform weights $C/9$. For $c\ne0$ each factor is $7/3$. Fixing the second output determines $s$ as an affine function of $t$, leaving a genuine quadratic in $t$. This gives six outputs, enough since $49/9<6$.

The unsheared expression $P(a,0)P(d,0)$ would demand nine outputs for $(s+t^2,s+t)$, which has only six. The calculation shows exactly where independent diagonal tests lose the cross term.

## Application and limits

For a symmetric bilinear product $B$ on a ternary space $V$, consider $x\mapsto x+B(x,x)$. Take a descending chain of ideals from $V$ to zero. At each step $K\supset T$ allow either $\dim(K/T)\le2$ or $B(K,K)\subseteq T$ in any dimension. Choosing sections of successive quotients gives the three rules above. The image has size at least $2^{\dim V}$. The theorem `flat` transports this result to any [legal flat with a projected product](../products) admitting such a chain in the [OpenGoat question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2).

The proof also allows starting with any quotient having the shared test property in some linear parametrization. The parametrization in `Traced` need not be injective. A smallest failure of that **weighted** assertion can have no nonzero ideal of dimension at most two and no nonzero ideal with zero square. Minimality for image size alone does not supply the weighted premise. The [unconditional bound](../kernels) still applies without the chain.

## Reproduction

[checks.py](checks.py) enumerates all $3^{10}=59,049$ choices of a homogeneous quadratic part and a linear part in two dimensions. It gives each point the reciprocal of its fibre size. It minimizes over all integral orders allowed by the local sum constraint by taking the largest remaining marginal loss. Once weights differ by at most a factor of three, nine further unit losses divide them all by three up to ties. The normalized objective then increases by $9/8$ every three degrees.

| Dimension of square span | Maps | Least local guarantee |
|---:|---:|---:|
| 0 | 81 | 1 |
| 1 | 8,424 | 2 |
| 2 | 50,544 | 4 |

The script also checks every normalized plane and the two-factor estimate for the last case above. These checks are independent of the Lean proof.

From this directory run

```sh
python3 -B checks.py
python3 -B ../kernels/export.py mass > Mass.lean
```

The Mathlib-only export also passed Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [audit](../../MassAudit.lean) lists the results. From `lean/mettapedia` run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py MassAudit
```
