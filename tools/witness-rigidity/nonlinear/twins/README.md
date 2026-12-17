# Opposite rows force a whole affine graph

Let $Q$ be any vector of quadratics over $\mathbb F_3$, with two inputs of length $m$ and a witness of length $k$. Assume

$$
\exists z,\ Q(x,y,z)=0
\quad\Longleftrightarrow\quad
x_i=0\implies y_i=0\ \text{at each site}.
$$

The [projection question](https://opengoat.com/c/pnp/t/bc4708d0085543ff8b643573a64009fc47355fb1824a7334ad85d9600a9d9f58) asks if $2k\le m$ is possible at large lengths. Here is a necessary local condition. It allows arbitrary cross terms between all inputs and witnesses, any number of equations, and arbitrary choices of witnesses. It applies also to the [two-increment problem](../masks).

Fix **any** legal $(x,b)$ with $2\lvert\operatorname{supp}x\rvert<m$. For $z$ fixed, the second-input derivative at the center is the linear map
$$
J_z(t) = Q(x,b+t,z)-Q(x,b-t,z).
$$

**If all $J_z$ are injective, then $m<2k$.** This needs injectivity at just the one input, but for all $z$, including indices which are never witnesses at that input. There is also a coordinate-independent obstruction. For a half-size projection form
$$
\mathcal D_{x,b}=\{(d,e):d\ne0,\ \exists v,\ Q(x,b+d,v+e)=Q(x,b-d,v-e)\}.
$$

* Every linear map $L:\mathbb F_3^m\to\mathbb F_3^k$ has some nonzero $d$ with $(d,Ld)\in\mathcal D_{x,b}$.
* There are at least $2\cdot3^k$ such oriented directions in total. Equality requires the entire set to be $\{d_0,-d_0\}\times\mathbb F_3^k$ for a single nonzero $d_0$.

These statements are checked in Lean. In particular a candidate for half size must have the stated collisions at every eligible center. Neither collision count nor failure of a derivative test by itself gives a construction.

## Proof from two rows and one center

Choose $u_i=0$ at the nonzero coordinates of $x$ and $u_i=1$ elsewhere. Both $x+u$ and $x-u$ have full support. For every $t$ choose indices $z,w$ with
$$
Q(x+u,b+t,z)=Q(x-u,b-t,w)=0.
$$
Assume for now that all $J_v$ are injective. For a fixed ordered pair $(z,w)$ the difference of these equations is affine in $t$, with linear part $J_{-z-w}$. Indeed the two arguments have center $(x,b,-z-w)$, and the difference of the values of a quadratic at opposite offsets is linear in the offset. Thus $t$ is determined by the pair.

If $2k\le m$, counting forces $m=2k$ and **every ordered pair occurs at exactly one $t$**, with no repeated $t$ across distinct pairs. This is the point where coverage of both entire rows matters.

### Extracting a linear map

Fix $v$ and write $c=(x,b,v)$. For each $e$ the pair $(v+e,v-e)$ determines $t(e)$. Put $h(e)=(u,t(e),e)$. Then $Q(c\pm h(e))=0$. The linear map
$$
D_c(a)=Q(c+a)-Q(c-a)
$$
vanishes on all $h(e)$ and hence on $h(e)-h(0)=(0,t(e)-t(0),e)$. For a fixed $e$, the middle component solving the latter linear equation is unique because $J_v$ is injective. So $H(e)=t(e)-t(0)$ is additive and therefore ternary linear. It is injective by uniqueness of the pair at each $t$.

Now fix $e$ and set $a=(0,H(e),e)$. The three values at $c+h(0)$ and $c+h(0)\pm a$ vanish by the construction at $0,e,-e$. Consequently the second difference in direction $a$ is zero everywhere. At $c$ the first symmetric difference in this direction also vanishes. Together they imply

$$
Q(x,b+H(e),v+e)=Q(x,b,v).
$$

This proves more than an exclusion. For **every** $v$ the fiber through $(x,b,v)$ contains a full affine graph over the witness space. Taking $v$ to be an actual witness forces $b+H(e)$ to vanish outside the support of $x$ for every $e$. Since $b$ does too, $k\le\lvert\operatorname{supp}x\rvert$. That contradicts $m=2k$ at our sparse center.

An alternative proof is useful when $y\mapsto Q(x,y,z)$ is injective for every $z$. In this case every center $b$ has all $J_z$ injective. Holding $z$ fixed and matching the two equal indices on opposite rows gives every middle output as
$$
Q(x,b,z)=Q(0)+Q(u,d,0)+Q(-u,-d,0)
$$
for some $d$. Here $Q(0)$ is at the all-zero input and witness. The right side has no $z$ dependence. It has at most $3^m$ values, so every middle list has precisely this common image. The exact counting statement also uses the fact that interchanging the two indices forces the same $t$ if the two middle outputs coincide, and hence the indices agree. This gives another way of recovering the number of middle witnesses.

## Why directions must meet every graph

Replacing $z$ by $z+Ly$ leaves exactness unchanged. If a direction graph were missed, every derivative at that same center in these coordinates would be injective. Indeed any nonzero vector in a kernel gives exactly a forbidden miss. The first theorem rules this out.

Take a uniformly random linear map $L$. For $d\ne0$ the value $Ld$ is uniform, by translating $L$ by rank-one maps. The expected number of oriented directions on its graph is $\lvert\mathcal D_{x,b}\rvert/3^k$. Each graph meets at least two because the negative of a direction is present. At equality every graph meets exactly two. If two directions had independent first components, one could prescribe both values of $L$, giving four directions including negatives. Thus all first components lie on one line. Symmetry and the count fill both copies of the whole witness space.

## Sharp controls and limits

The sparse threshold is sharp for an argument confined to these three rows. Take $m=2,k=1$, rows $x=(1,t)$, second inputs $(a,b)$, and equations
$$
(1+t)(a+b-z)=(1-t)(a-b-z)=0.
$$
Both outer rows cover everything. In the middle row $b=0$ and $a=z$ are necessary and sufficient, giving exactly one active coordinate. The middle derivative is invertible. This example only handles the three rows specified.

The singular case truly occurs even in exact projections with the two-increment property. On one site use
$$
(1-z)y+z-x^2=0,\qquad z^2-z=0.
$$
At $x=0$ only $y=z=0$ works. At either sign, $z=1$ works for every $y$. Both indices occur. The derivative in $y$ at $z=1$ is zero. Products have $k=m$, and the baseline $z=x^2$ needs no change at any allowed probe.

The independent program `python3 -B local.py` also checks 18 affine graphs in an example with nonlinear second-input terms whose derivative is regular at only some centers. It enumerates the 27 everywhere invertible ternary matrix families $I+zD$ in dimension two, tests all common mixed matrices and finds 432 pairs of translated partitions. Finally it checks all 4,096 symmetric direction sets for two inputs and one witness coordinate. The four smallest sets meeting every graph are exactly the four choices of line in the theorem.

## Proof locations

The [Lean modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) start with `Twin` and share the namespace of that name under WitnessRigidity. The audit is `TwinAudit.lean` in the [replay directory](../..).

| Result | Declaration |
| --- | --- |
| Equality gives a bijection of pairs with second inputs | `grid`, `Rows.fill`, `chords` |
| Affine graph in every middle fiber | `Chords.add`, `Chords.fiber`, `affine_graph` |
| Half-size exclusion at one legal center | `single` |
| Alternative image proof | `exchange`, `exact_count` |
| Changes of witness coordinates and minimum direction count | `blocks`, `Barrier.bound`, `Barrier.minimal`, `price` |

Opposite full masks are used in [earlier OpenGoat work](https://opengoat.com/c/pnp/t/0e73d398e343) and in the [no second-input and witness products analysis](../clashes). The shared center of a pair of different witnesses, extraction of an affine graph from full pair coverage, and the resulting direction requirement are the contributions developed here. The incidence count uses elementary finite linear algebra. No priority claim is intended. A remaining issue is to control the singular directions simultaneously across many input centers.
