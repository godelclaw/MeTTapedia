# How many colors must a separating quadratic map use?

Write $x_i=a_i+b_i$ and $y_i=a_i$ over $\mathbb F_3$. A pair is legal unless $(a_i,b_i)$ is $(1,2)$ or $(2,1)$. Thus the set of legal words is

$$
G=\{(x,y): x_i=0\implies y_i=0\text{ for all }i\}.
$$

Let $P$ be any vector of quadratics, including linear and constant terms. A color is the full vector $P(x,y)$. Suppose every color determines legality. The [OpenGoat question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2) asks whether $|P(G)|\ge 2^m$ on $m$ sites.

| Sites | Proved lower bound on legal colors | Attained upper bound |
| --- | ---: | ---: |
| 0 | 1 | 1 |
| 1 | 2 | 2 |
| 2 | 4 | 4 |
| 3 | 8 | 8 |
| 4 | 10 | 16 |
| 5 | 11 | 32 |
| $m\ge 4$ | $2m+1+\mathbf 1_{m\equiv1\bmod 3}$ | $2^m$ |

The upper bound uses the separate marks $x_i^2-(y_i-x_i)^2$. Illegal letters have mark $-1$. Legal ones have marks in $\{0,1\}$, and all binary patterns occur. The exponential lower bound remains open from four sites on.

**Consequence for [quadratic projections](https://opengoat.com/c/pnp/t/bc4708d0085543ff8b643573a64009fc47355fb1824a7334ad85d9600a9d9f58).** If the equations have no input–witness products they read $P(x,y)=T(z)$. Exactness forces separation and $P(G)\subseteq\operatorname{im} T$. Even an arbitrary map $T$ of $k$ trits must satisfy $3^k\ge |P(G)|$. For $1\le m\le 5$ this rules out $2k\le m$. In particular two trits supply only nine colors for four sites. These arguments permit arbitrary mixing among input sites, all interactions within the witness, and any number of output equations. With input–witness products the set against which the color is compared can depend on the input. The reduction then fails.

## The cost of the full observation

Translate the colors so $P(0)=0$ and let $r$ be the dimension of their span on $G$. No extra coordinates arise off $G$. Indeed a quadratic vanishing on $G$ vanishes for all $y$ at every full sign vector $x$. Its difference under any fixed change in $y$ is affine, so vanishes on all inputs. Its value at $y=0$ vanishes everywhere.

The legal indicator has degree $4m$. One proof uses the uniform sum over each letter. All monomials of degree less than four have zero sum, whereas the legal indicator sums to $7=1$ in the field. Tensor these functionals on the sites. In coordinates on the color span, write $A=P(G)$. Then

$$
1_G(p)=\sum_{z\in A}\prod_{i=1}^{r}(1-(P_i(p)-z_i)^2).
$$

It follows that $r\ge m$. Moreover **if $3$ divides $|A|$, then $r>m$**. In the sum one can subtract the same product for $z=0$ from every summand. In each difference at least one degree-four factor is replaced by a difference of degree at most two. This gives degree at most $4r-2$.

## A split that always doubles the smaller bound

Suppose a nonconstant affine reading $q$ of the colors omits a value on $G$. There is a legal single-site direction $v$ with nonzero square coefficient $a$ for $q$. Otherwise every line from zero to a legal letter at that site, with other sites legal, has affine restriction. It must be constant since it omits a value. Removing letters one at a time gives constancy throughout $G$.

Put zero in that site and vary the word $p$ on the rest. The restriction to $p+t v$ is $g(p)+b(p)t+at^2$, with $b$ affine. Its center in $t$ is $ab(p)$. Its values at the center and one step from it differ by $a$. The omitted value determines those two values in order. This supplies two affine sections over the smaller problem, each preserving legality in both directions. Their legal colors are disjoint. Thus any lower bound at $m-1$ doubles.

In the remaining case $A$ meets every affine hyperplane of its span. The [Brouwer–Schrijver blocking bound](https://ir.cwi.nl/pub/9858/9858D.pdf) gives $|A|\ge2r+1$. Here is its degree proof. On the dual space take the product of $1-\ell(z)$ over nonzero $z\in A$. This function of $\ell$ is the indicator of the origin and has degree $2r$. The number of factors bounds its degree. These steps yield the linear bound by induction. At $m=4$, reaching nine colors would require $r=4$, contrary to the divisibility test. More generally the same improvement applies whenever $2m+1$ is divisible by three.

## Why seven colors fail on three sites

A seven-point blocking set can exist in dimension three. The new ingredient is a restriction on the multiplicities of parallel slices that uses the common quadratic map. The following lemma holds for every $m\ge3$.

**Lemma.** Let $q$ be a quadratic scalar and $R$ any vector of quadratics, with $(q,R)$ separating. If $R=0$ on legal inputs whenever $q\ne0$, then $q$ takes values in $\{0,c\}$ on the entire input space for some $c$.

In particular, suppose a scalar affine reading of $P$ has at most one legal color above each of $1,-1$. Subtract the affine interpolation of those two output vectors from $P$ to obtain $R$. Unused levels can be filled arbitrarily. Keeping $q$ preserves the original output. The lemma forces an omitted value, so a blocking set of legal colors with a nonconstant reading of this kind is impossible.

### Proof of the lemma

Call a change of $y$ alone vertical. A fact used repeatedly is that an affine function vanishing for all $y$ on the full sign vectors $x$ vanishes everywhere. Every $x$ is the negative sum of two sign vectors, an affine combination over this field. In particular any invariance under vertical translation that holds at all full signs extends everywhere, since differences of quadratics are affine.

**An active square.** Suppose some vertical direction $v$ has square coefficient $a\ne0$ in $q$. On full signs shift the origin along $v$ to remove the linear term in $q$. With $t$ measured from this center, write

$$
q=d+a t^2,\qquad R=C+B t+E t^2.
$$

All three points are legal. Testing the center and both endpoints gives
$C=-(1+ad)E$ and $(d+a)B=0$.

If there are two perpendicular vertical directions of nonzero square coefficients $a,b$, center both. Perpendicular means their mixed coefficient in $q$ is zero. Write $q=d+a t^2+b u^2$. Applying the center formula first on each row and then on each column gives

$$
R=C+E t^2+H u^2+Dtu,\quad
H=-abE,\quad C=-(1+ad)E=-(1+bd)H.
$$

If $E\ne0$ the two expressions for $C$ fix $d$. If $D\ne0$, the endpoint test with $u=1$ gives $d+a+b=0$. Thus either $R$ vanishes on all full signs or every centered pair has the same $d$. In the first case $R$ is invariant under every vertical shift. The single quadratic $q(0,y)$ cannot isolate the origin of three or more trits. A direct proof is in `PaletteTransverse`. In the second case the two center locations are affine functions of the input. There is a nonzero vertical shift preserving both since $m\ge3$. The formulas show that this shift preserves both outputs, first at full signs and then everywhere. Either case violates separation at $x=0$.

There remains just one active direction up to the kernel of its polar row. Write $u(p)$ for the signed displacement from the center, $E$ for the square coefficient of $R$ and $D(w)$ for its mixed coefficient in $v,w$. For a vertical $w$ perpendicular to $v$ the center formula implies

$$
\Delta_w R(p)=u(p)D(w)-aE\,\Delta_w q(p).
$$

This holds first at full signs and extends by affinity. Choose $w\ne0$ perpendicular to $v$ and killing the linear part of $q$ at zero. Its square coefficient vanishes, by the two-direction exclusion. Hence $\Delta_w q(0)=0$ and separation forces $u(0)\ne0$, $D(w)\ne0$. At full signs move the center along this $w$. The coefficient $B$ varies affinely with nonzero slope $D(w)$, and $d+a$ is affine there. Their product vanishes. At least two of the three positions have $B\ne0$, so $d=-a$ everywhere on the full signs.

Every perpendicular vertical shift now preserves $q$ on full signs, hence everywhere. The difference identity at zero makes $D$ injective on the perpendicular vertical space. For each site $i$ choose $x$ with just that site zero and $u(x,0)\ne0$. This is possible since the two opposite choices of the other signs have affine midpoint zero. Take a nonzero perpendicular $w$ with $w_i=0$. Both points are legal and their $R$ values differ. Since $q$ is unchanged it must be zero at both, giving center value $-a$ there as well.

The center value is quadratic in the original input. Knowing its constant value at all full signs and one point with each possible single zero determines its square coefficient in each $x_i$ by the three-point sum. Those coefficients vanish. Affine interpolation in each $x_i$ now gives the constant center value everywhere. Thus $q$ only takes values $0,-a$.

**No vertical square.** Now $q$ is affine in $y$ at fixed $x$. If its slope in some direction $v$ is nonzero at a sign vector, choose two such sign vectors opposite outside at most one site. Indeed, if the opposite sign vector has zero slope, flipping a suitable one of its signs must change the slope or this affine function of $x$ would vanish identically. On either slice,

$$
R=(q^2-1)E,
$$

where $E$ is the fixed square coefficient of $R$ along $v$. This follows by testing the three points in that direction at each $y$. If $E\ne0$, both linear parts of $q$ in $y$ have the same kernel by comparing the vertical square coefficients of $R$. A nonzero change of $y$ in that kernel and zero at the possible exceptional site preserves both outputs at the affine midpoint. If $E=0$, preserve the one scalar slope at the midpoint instead. Its $x$ vanishes outside that site, so the change takes a legal input with $y=0$ to an illegal one.

Hence $q$ depends only on $x$. For each $i$, it cannot be nonzero at two words with opposite nonzero $x_i$. At each word the difference in $R$ from $y=0$ to $y=e_i$ would vanish. By affinity it would vanish at their midpoint, with $x_i=0$. Thus $q$ vanishes on one whole hyperplane per coordinate. Three such coordinates force it to be identically zero by taking the third mixed difference. This proves the lemma.

### The finite geometry

For three sites take four affinely independent legal colors and use barycentric coordinates on their span, extended affinely to sum to one on the ambient space. There are at most three other colors if the asserted bound fails. Pad the list with repeats if necessary. Let the four rows of their barycentric coordinates be $a,b,c,d\in\mathbb F_3^3$. Their sum is $(1,1,1)$.

* Every row contains $-1$, by blocking. Every row must also have a $1$ or at least two entries equal to $-1$, by the lemma applied to that coordinate.
* Every pair of rows has a sum containing $-1$, by blocking applied to their sum.
* No two rows can agree. Their difference would have one occurrence each of $1,-1$ at the corresponding vertices and zeros elsewhere.

These conditions are inconsistent. `planes` in `PalettePlanes` checks the three free rows by kernel reduction. The independent program `python3 -B checks.py` enumerates ordered columns using all thirteen directions after dropping the last barycentric coordinate. Of the 19,683 lists, 18,345 omit a level and the remaining 1,338 have slice counts $1,1,5$ in some direction. A four-dimensional control exhibits nine abstract points that survive both parallel-plane tests. The divisibility argument is what excludes them as a color image at four sites.

## Proof index and scope

The proofs are in the [WitnessRigidity directory](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) under `Mettapedia.Combinatorics.WitnessRigidity.Palette`. The module names start with `Palette`.

| Result | Lean declaration |
| --- | --- |
| Slices with two singleton colors | `Small.pair`, `Cut.sparse` |
| Observation degree and strict rank when the color count is divisible by three | `count_degrees`, `full_frame` |
| Binary affine sections | `section_value`, `doubling` |
| Blocking bound and the seven-point obstruction | `blocking`, `geometry` |
| Output floor in the original coordinates and $2^m$ through three sites | `pair_floor`, `through_three` |
| Arbitrary witness alphabet with no mixed terms | `Recognizes.bound`, `beyond_half` |
| Example attaining $2^m$ | `marks_example` |

The degree and blocking arguments use classical polynomial methods. The product test uses the existing observation tensor and the mark from the [sparse construction](../masks). The binary sections, the two-singleton restriction, the small-dimensional conclusions and their combination with divisibility are the contributions developed here. No priority claim is made. The checker `PaletteAudit.lean` lists the results for `replay.py` in the [experiment directory](../..).

The next obstruction is quantitative. A scalar level that identifies several legal colors would have to constrain several residuals at once. The proof above uses their common value on every point of the level. It gives no such estimate for a general small set.
