# How collisions constrain a quadratic representation

Let $G$ be the ternary words $(x,y)$ with $x_i=0\Rightarrow y_i=0$ at each of $m$ sites. The change $x=a+b,\ y=a$ gives the [OpenGoat projection problem](https://opengoat.com/c/pnp/t/bc4708d0085543ff8b643573a64009fc47355fb1824a7334ad85d9600a9d9f58). A sign vector has every entry nonzero. Its row in $G$ contains **every** $y$.

Consider a vector $P(x,y)$ of ternary polynomials of degree at most two. We count the colors $A=P(G)$. We also study exact tests
$$
(x,y)\in G \quad\Longleftrightarrow\quad \exists z\in\mathbb F_3^k,\ P(x,y)=T(x,z).
$$
Here $T$ can contain arbitrary quadratic terms including $x_i z_j$. The model excludes $y_i z_j$ terms. The [independent-increment question](../masks) allows all three kinds of mixed terms. The following bounds do not need any hypotheses on the choice of baseline or increments.

| Hypotheses | Conclusion |
| --- | --- |
| At fixed $x$, equal colors imply the same legality | $\lvert A\rvert\ge(3/2)^m$ |
| Every realized vertical difference has polar rank at least its support size | $\lvert A\rvert\ge(9/5)^m$ |
| A vertical derivative has rank $m$ somewhere, $m>0$ | $\lvert A\rvert^2>3^m$ |
| A vertical derivative has rank $m$ at $(x,b)$ with $2\lvert\operatorname{supp}x\rvert<m$, and the test is exact | $m<2k$ |
| The polar rank condition above, coverage of sign rows, and the homogeneous witness quadratic determines its input up to sign | $m<2k$ for $m\ge19$ |

The second and third conclusions exclude $2k\le m$ for positive $m$ whenever a single list of $3^k$ colors covers $A$, for instance if $T$ depends only on $z$. The last two allow a different list for every $x$. We give the equality argument first.

## What happens at exactly half size?

The vertical derivative at $(x,b)$ is the linear map
$$
y\longmapsto P(x,b+y)-P(x,b-y).
$$
Call the center regular when this map is injective. For any direction $u$ the difference $P(x+u,b+y)-P(x-u,b-y)$ has the same linear part in $y$. Take $u_i=0$ where $x_i\ne0$ and $u_i=1$ elsewhere. Both endpoints in $x$ are signs. Their output differences contain $3^m$ distinct values at a regular center. If they use one common palette $A$, the $\lvert A\rvert$ diagonal pairs all give zero, proving the strict bound. A second sufficient condition is injectivity of $y\mapsto B_P(d,(0,y))$ for some direction $d$, where $B_P$ is the polar. Use two inputs with fixed difference $2d$ and vary their common $y$ coordinate. The common first-coordinate center can be chosen to keep both endpoints on sign rows.

Now suppose the two rows have separately indexed lists of length $N=3^k$. Necessarily $3^m\le N^2$. At equality every pair of indices occurs exactly once. To see the cost of this, subtract the value at $b$ from the output on each row. Write $f(t)=P(x,b+t)-P(x,b)$ and let $L(t)=B_P((u,0),(0,t))$. The centered colors on the two rows, negating the second, are
$$
a(t)=f(t)+L(t),\qquad c(t)=-f(-t)-L(t).
$$
Their sum $D(t)=f(t)-f(-t)$ is additive and injective. Every pair of values $a(s),c(t)$ occurs as $a(w),c(w)$ for some $w$, by equality in the counting bound.

### A finite group lemma

Let $a,c$ be maps between finite abelian groups vanishing at zero. Assume that their sum $D$ is additive and injective, and that $(a,c)$ fills the product of its two images. Then
$$
t\longmapsto a(t)-c(-t)
$$
is a bijection onto the image of $D$. This part needs no polynomial hypothesis.

Indeed the image of $D$ is a subgroup in which each element has a unique sum representation. Each individual summand belongs to it, by pairing with zero. If $a(s)-c(-s)=a(t)-c(-t)$, cross addition and uniqueness give $a(s)=a(t)$ and $c(-s)=c(-t)$. Now $D(-v)=-D(v)$ at $v=s,t$ gives $a(-s)+c(s)=a(-t)+c(t)$. A second use of uniqueness gives $c(s)=c(t)$ and hence $s=t$. Finiteness proves surjectivity.

### Applying the lemma

Here $a(t)-c(-t)=2f(t)$. Thus the entire middle image is a translate of the subgroup. Write $U(z),V(z)$ for the centered list entries, again negating the second. All $N^2$ sums $U(z)+V(w)$ are distinct and in the subgroup, so the $N$ differences $U(z)-V(z)$ are distinct and in it as well. If $z_0$ witnesses $(x,0)$, quadraticity gives
$$
U(z)-V(z)-(U(z_0)-V(z_0)) = 2(T(x,z)-T(x,z_0)).
$$

Consequently **every middle list entry is attained**, and the entries are distinct. Soundness gives $3^k\le 3^{\lvert\operatorname{supp}x\rvert}$. This contradicts the small support assumption at equality. The midpoint identity is the only property of the witness lists used here beyond coverage and soundness. It permits arbitrary witness dependence in their common part.

In particular, if $P$ is affine in $y$ at fixed $x$, the origin is regular. An element in the kernel of the linear part there would collide with the unique legal $y=0$. The argument extends the opposite-mask reasoning of [OpenGoat 0e73d398e343](https://opengoat.com/c/pnp/t/0e73d398e343) to an arbitrary number of second-variable quadratic directions under regularity. Their one-direction result does not assume regularity. These are different hypotheses.

## Rank from one collision

For $d\in\mathbb F_3^m$ let $T_d$ consist of all $p$ such that $P(p)=P(p+(0,d))$. This is an affine system with linear part $H_d:p\mapsto B_P((0,d),p)$. Let $t$ be the support size of $d$. If $T_d$ contains a legal $p$, and colors determine legality within each row, then
$$
\operatorname{rank} H_d\ \ge\ t.
$$

At each active site take the direction erasing its letter at $p$. Their $H_d$ images are independent. In a nontrivial relation, choose the overall sign so at least one coefficient is $1$. Coefficients $1,-1,0$ erase, negate or keep a letter, all preserving legality. The resulting input remains in $T_d$. Its partner is illegal at the erased site, a contradiction.

For a fixed $d$ the number of points of $T_d$ on sign rows is at most $6^m/2^t$. If nonempty there, project the affine space to its $x$ coordinates. For image dimension $h$, at most $2^h$ choices remain on signs by taking pivot coordinates. Each has at most $3^{2m-t-h}$ lifts. Summing over $d$ gives at most $12^m$ same-row collisions. Cauchy over the $2^m$ rows gives at most $24^m$ collisions with rows allowed to differ. The $6^m$ inputs therefore require at least $(3/2)^m$ colors.

If **all nonempty** $T_d$ have rank at least $t$, the number of same-row collisions over all rows is at most
$$
E=\sum_d\lvert T_d\rvert\ \le\ 9^m(1+2/3)^m=15^m.
$$
This condition holds whenever every realized difference occurs at a legal point and colors determine legality within each row. For example, with $P$ affine in $y$ one can move either endpoint to $y=0$.

The qualification is essential. On four sites use
$$
P=(x,y_1,(x_1 y_j)_{j>1},((y_1-1)y_j)_{j>1}).
$$
The output recovers everything except when $x_1=0,y_1=1$, in which case every completion is illegal. For $d=(0,1,1,1)$ the collision space has codimension two. The derivative at zero is regular, so the first argument still works.

## Using all rows to control the signs

Let $\omega$ be a primitive cube root of unity. For an output functional $\ell$ set
$$
S_\ell(x)=\sum_y \omega^{\ell P(x,y)}.
$$
The squared magnitude is a constant times an affine-subspace indicator in $x$. To see this, write the two $y$ variables in the square as $b+d,b-d$. Summing first over $b$ kills all $d$ outside the radical of the $y,y$ polar of $\ell P$. On that radical the remaining character is linear in $d$, so the sum vanishes unless its coefficient is zero, a system of affine constraints on $x$. On the active set the squared magnitude is $3^m$ times the radical cardinality.

An affine subspace of codimension $c$ contains at most a fraction $2^{-c}$ of the signs. The square of that fraction is at most its density $3^{-c}$ in the whole space. Therefore
$$
3^m\left(\sum_{x\ \mathrm{sign}}\lvert S_\ell(x)\rvert\right)^2
\le 4^m\sum_x \lvert S_\ell(x)\rvert^2.
$$
Averaging over $\ell$ bounds collisions over all sign inputs by $(4/3)^m E$. With $E\le15^m$ this proves the $(9/5)^m$ color bound.

For different witness lists take $H(z)=B_T((0,z),(0,z))$, twice the homogeneous witness quadratic. Write $E(H)$ for the number of ordered pairs in the same fiber. By the radical computation, for every $x$,
$$
\left|\sum_z\omega^{\ell T(x,z)}\right|
\le\left|\sum_z\omega^{\ell H(z)}\right|.
$$
Count all solutions on sign rows by character orthogonality. The preceding two estimates and Cauchy over $\ell$ bound their number squared by $(4/3)^m E\,E(H)$. Coverage requires at least $6^m$ solutions. Hence
$$
27^m\le E\, E(H).
$$
Under the rank condition this gives $9^m\le5^m E(H)$. A homogeneous map determining its input up to sign has $E(H)\le2\cdot3^k$. For example one can square in a field extension. Componentwise squaring has energy $5^k$ and falls outside this low-energy case for $k\ge2$. If $2k\le m$ we would have $(81/75)^m\le4$, impossible from $19$ on.

## Verification and provenance

The [Lean modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) start with `Clash`. The character proofs use integer sums of the trace, twice the real part of each phase. `ClashAudit.lean` gives the declarations for [fresh replay](../..).

| Result | Declaration in `Clash` |
| --- | --- |
| Unique sums and middle differences | `Split.reflect`, `Split.middle`, `Split.bound` |
| Two lists and an additive midpoint | `price`, `between`, `regular_bound` |
| Exclusion from one regular derivative | `Regular.excludes`, `central`, `affine_strict` |
| Fixed palette from a regular derivative or homogeneous direction | `Regular.colors`, `homogeneous` |
| Rank and color lower bounds | `certificate`, `unrestricted`, `conditional`, `exclusion` |
| Coupled energy and half-size obstruction | `primal`, `obstruction`, `cost_bound`, `half` |

The independent check `python3 -B local.py` constructs all 1,242 single-site quadratic partitions, checks the row estimates on 944 of them and tests 39,366 coupled scalar pairs. Of 59,049 centered quadratic maps of the ternary plane, 60 give a factorization into two sets of three as in the lemma. Of these, 48 are nonlinear. For instance $a(s,t)=(s,s^2)$ and $c(s,t)=(0,t-s^2)$ give a curved factor. The script also checks a cubic example and the four-site failure of the unrestricted rank hypothesis.

Quadratic differencing, radical sums, finite group factorizations and character orthogonality are classical. The two-row setup comes from the opposite-mask work linked above. The contributions developed here are the erasure certificate, the use of squared sign density with collision energy, the equality argument through the reflected factorization, and the resulting projection bounds. We make no priority claim. For the [color problem](../colors), a common palette of at least $2^m$ remains conjectural beyond three sites. The missing cases for the projection problem include singular centers and mixed terms between $y$ and $z$.
