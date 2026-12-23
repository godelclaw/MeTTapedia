# Classification at minimum derivative rank

For the [ternary separation problem](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2), a letter $(a,b)$ has coordinates $(t,y)=(a+b,a)$ and is legal if $t=0$ implies $y=0$. Consider a quadratic map
$$
P(x)=d+Lx+B(x,x),\qquad H=B+B^\top,\qquad J_c=L+H(c,-)
$$
over $\mathbb F_3$, with $m$ letters and any number of output coordinates. A sign centre has $t_i\ne0$ at every site.

**[Classification](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignRankPairs.lean).** The following conditions are equivalent.

1. The legal and illegal images are disjoint, and the rank of $J_c$ is at most $m$ at every sign centre.
2. Up to translation and an injective linear map on the outputs, $P$ is a product of the following one-letter maps, with a separate parameter at each site.

| Vertical square | Map on all letters | Legal image | Illegal image |
|---|---|---|---|
| Nonzero | $(y-ht)^2-t^2$ for arbitrary $h$ | $\{0,-1\}$ | $\{1\}$ |
| Zero | $(1+ht)(t,y)$ for $h=\pm1$ | $(0,0)$ and $(-h,z)$ for every trit $z$ | $(0,\pm1)$ |

Here $v_i$ increases $y_i$ by one at fixed $t_i$, and the vertical square is $B(v_i,v_i)$. If exactly $s$ squares vanish then

$$
\boxed{N=2^{m+s},\qquad \dim \operatorname{aff} P(\mathrm{legal})=m+s.}
$$

In fact the set of all differences of legal values is itself a subspace of dimension $m+s$. Every nonzero vector in it occurs, up to sign, between a legal output and an illegal one. A linear postprocessing preserves the verdict exactly when it is injective on this subspace. This conclusion allows an unrestricted decoder.

The [derivative lower bound](../quadratic) gives rank at least $m$ at each sign centre. The theorem leaves the general $2^m$ question open only for maps with rank **greater than** $m$ somewhere on that set. The [minimum output dimension result](../minimum) follows by setting the output dimension to $m$, which forces $s=0$.

## How to rule out all interactions

At a sign centre let $u_i$ retain only the centre letter at site $i$. Use the radial and vertical columns $A_i=J_cu_i$, $D_i=J_cv_i$, and set $E_{ij}=H(v_i,v_j)$. In characteristic three $E_{ii}=-B(v_i,v_i)$.

By [matching](../quadratic), a site with both columns nonzero belongs to a unique pair with equal radial columns and proportional nonzero vertical columns. Conversely two proportional nonzero vertical columns at distinct sites give such a pair. One vector for each nonzero column direction forms a basis. By [the mixed-pair theorem](../mixed) every paired site and every site incident to a nonzero off-diagonal $E_{ij}$ has zero vertical square. Two more steps suffice.

### A matched pair has $E_{ij}=0$

Suppose a matched pair has $Z=E_{ij}\ne0$. Let $\beta$ read the coordinate of $D_i$ in the matching basis. The [two-site comparisons](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignRankVertical.lean) give $\beta Z=0$ and put $Z$ in the vertical span. More explicitly, compare opposite shifts along $i,j$ using the radial dual and its sum and difference with $\beta$. A vertical reading killing every vertical column must also kill $Z$.

Move the centre by $\pm v_i$. The vertical column $D_i$ stays fixed, and $D_j$ moves off its line. Since $A_i$ is affine along this line and initially nonzero, at least one of the two new centres must pair $i$ with a third site $k$. Consequently $\beta E_{ik}\ne0$. This is where a third site becomes necessary.

Rescale the vertical directions at $j,k$ by signs so that
$$
\beta(D_i,D_j,D_k)=(1,1,0),\qquad
\beta(E_{ij},E_{ik},E_{jk})=(0,1,c).
$$
Here and below the notation applies each form entrywise. Choose $\mu$ killing the radial span with $\mu E_{ij}=1$. This is possible since the radial and vertical spans meet only at zero. Adding a multiple of $\beta$ makes $\mu E_{ik}=1$. Write $\mu E_{jk}=d'$.

At opposite shifts by $\sigma(xv_i+yv_j+zv_k)$, $\sigma=\pm1$, label each site by $\sigma\mu$ of its new radial column if $\beta$ detects the new vertical column. Every nonzero label occurs evenly by matching. Outside the three sites the two signs cancel. The remaining contributions are as follows, with $U,V,W$ arbitrary linear forms in $x,y,z$.

| Site | Label | Count when nonzero |
|---|---|---|
| $i$ | $U+\sigma x(y+z)$ | $1+\sigma z$ |
| $j$ | $V+\sigma y(x+d'z)$ | $1+\sigma cz$ |
| $k$ | $W+\sigma z(x+d'y)$ | $\sigma(x+cy)$ |

This is impossible. At $z=0$, $x=1$ and $y=\pm1$ the first two linear forms must agree. More precisely they agree on the plane $z=0$. For $z=1$, testing the origin and the two axes before the remaining four points eliminates all choices. [The finite proof](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignRankParity.lean) uses kernel reduction. [The application](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignRankPaired.lean) derives exactly this table from the original map.

### Independent choices of signs rule out every other $E_{ki}$

Suppose $E_{ki}\ne0$ for $k\ne i$. Then $E_{ii}=0$. Set $R_j=H(u_j,v_i)$ and $Q=R_i+D_i$. At a sign centre where both $D_i$ and $Q$ are nonzero, **$Q$ must equal some $R_j$ with $j\ne i$ and $E_{ji}=0$**.

Indeed along $v_i$ the column $D_i$ is fixed, and $A_i$ has slope $Q$. At some point $A_i\ne0$, giving a partner $j$. By the first step $E_{ji}=0$, so $D_j$ is fixed too. Thus the partnership persists along the entire line. Equating the slopes of the two radial columns gives $Q=R_j$.

Take a reading $f$ detecting $E_{ki}$. Choose every letter independently from $(a,b)=(0,\pm1)$ so that $fR_j\ne2$ for every $j$. Now vary only $y_k$. The value $fQ$ runs through all trits. Choose the point with $fQ=2$. All $R_j$ except possibly $R_k$ are unchanged. In particular $fR_i\ne2$, so $D_i\ne0$. The required supplier of $Q$ can only be $k$, yet $E_{ki}\ne0$ excludes it. This proves [diagonality](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignRankOrient.lean).

## From diagonality to the exact representation

With no mixed vertical coefficient, the [change of sign argument](../turn) makes every site quiet. The [local classification and deletion theorem](../detach) eliminates all other mixed terms and gives the two forms in the table, followed by a common linear map. It also gives the count.

To check injectivity, each local model realizes every displacement in its output space between two legal values. Each nonzero displacement also occurs up to sign across verdicts. For a nonzero displacement of the product, choose one nonzero entry and orient the whole displacement to cross verdicts there. Realize all other entries between legal values. The global linear map cannot erase this displacement. See [the difference theorem](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignRankSpace.lean) and [the exact decoder criterion](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignRankRepresentation.lean).

Conversely each local model distinguishes the two verdicts. At every sign centre its outputs agree on opposite shifts along at least one of the radial and vertical axes. Thus the derivative uses at most one direction per site. This survives any linear recoding, and injectivity preserves separation. [Converse proof](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignRankConverse.lean).

## Checks and boundaries

Run `python3 -B checks.py` for an independent enumeration. It tries all $3^{11}=177147$ triples of linear forms and scalar parameters in the parity test. The two planar tests leave 19683 candidates. The nine points with $z=1$ leave successively 6561, 2997, 2025, 648, 288, 113, 27, 0 and 0. The script also checks all 125 three-site products of the five local models for separation, legal counts and both difference statements.

The separator $(t^2+u^2,y^2+z^2,ty+uz)$ on $(t,y),(u,z)$ has rank two at 12 sign centres and three at the other 24. It has ten legal values and five illegal values. Minimum rank at a single centre is insufficient for the classification.

The [Lean audit](../../SignRankAudit.lean) lists the declarations. Run `python3 -B ../kernels/export.py rank` here for the standalone source with Mathlib imports.
