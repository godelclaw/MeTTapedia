# Classification from the linear term in the vertical directions

For the [ternary separation problem](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2), write $(t_i,y_i)=(a_i+b_i,a_i)$ at site $i$. A word is legal when $t_i=0$ implies $y_i=0$ at every site. Put $P(x)=d+Lx+Q(x)$ with $Q(x)=B(x,x)$, $H(u,v)=B(u,v)+B(v,u)$ and $J_c=L+H(c,-)$. Let $v_i$ be the direction increasing $y_i$ by one with $t_i$ fixed. The output space can have any dimension.

Assume $P$ separates legal and illegal words and $\operatorname{rank}J_c\le m$ at every centre $c$ with all letter sums nonzero. The following conditions are equivalent.

1. $Lv_i=0$ for every $i$.
2. $L=0$.
3. The $C_i=Q(v_i)$ are linearly independent.
4. The $C_i$ are nonzero and pairwise distinct.
5. Every $C_i$ is nonzero and whenever $i\ne j$ and $C_i=C_j$, both $Q(v_i+v_j)$ and $Q(v_i-v_j)$ are nonzero.

In these cases the legal image has **exactly $2^m$ values**, with the complete form
$$
P(x)=d+\sum_i\big((y_i-s_i t_i)^2-t_i^2\big)C_i
$$
for some trits $s_i$. Thus the classification applies to every homogeneous quadratic separator of minimum derivative rank, including maps with more than $m$ output trits. See the [Lean statements](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnisotropicPairs.lean) and the [criterion on one and two sites](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnisotropicExclude.lean).

To see why 1 implies 5, compare zero with the illegal words $v_i$ and $v_i\pm v_j$. For these inputs the linear terms vanish. The [distinct square theorem](../twins) gives the equivalence of 3 and 4 and the [classification](../normal) from 3. The main step here is 5 implies 3.

**Boundary.** Failure of condition 1 is possible under both standing assumptions. For one letter $(t^2+t,(1+t)y)$ separates with four legal outputs and has derivative rank one at every sign centre. The [classification at minimum rank](../rank) includes nonzero vertical linear terms. The question with excess rank remains open in general.

## Eliminating matched pairs

At a fixed sign centre, let $u_i$ retain only the centre letter at $i$, and put $A_i=J_cu_i$, $D_i=J_cv_i$. Write $E_{ij}=H(v_i,v_j)$, so $E_{ii}=-C_i$. Assume 5. By [matching](../quadratic) and [the pair calculation](../twins), every matched pair lies in a single class of equal squares. We show that there are no pairs. Then the [three shifts of a single site](../twins) give independence.

Suppose $i,j$ are paired with $A_i=A_j=a$, $D_i=b$, $D_j=e b$ for $e=\pm1$. Write $C=E_{ii}=E_{jj}$ and $Z=e E_{ij}$. Here $C$ denotes the common **polar** coefficient. Condition 5 gives $C+Z\ne0$. Let $R,V$ be the spans of the radial and vertical columns. Choose $\alpha,\beta$ dual to $a,b$ and zero on the other basis vectors.

### The two readings

For a linear form $f$ put $U(f)=(fC,fC,fZ)$. The conclusions needed from the [two-site calculation](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnisotropicRadial.lean) are

$$
 U(\alpha)=U(\beta)=0,\qquad C\in R,\qquad
 f|_V=0\ \Longrightarrow\ fC=fZ .
$$

Here is the finite reduction. Use the same notion of a successful comparison $(\mu,\nu)$ as in [the four comparisons](../twins). Each comparison is determined by $\mu a,\nu b,U(\mu),U(\nu)$. Each triple now has only nine possible values.

* For $f$ annihilating $V$, test $(\alpha,f),(\alpha,\alpha+f),(\beta,\alpha-f)$.
* For $g$ annihilating $R$, test $(g,\alpha+\beta),(g,\beta-\alpha)$.

Together with the four original comparisons, if either dual triple is nonzero these force every such $f,g$ to kill $C+Z$. This puts $C+Z$ in $R\cap V=0$, a contradiction. When both dual triples vanish the second set of tests forces $gC=0$, hence $C\in R$. If $fC\ne fZ$ for some $f$ annihilating $V$, also test the first set for each $f'$ and $f+f'$ annihilating $V$, and $(g,\beta+f)$ for each $g$ annihilating $R$. Again every $f',g$ kills $C+Z$. All three [scalar implications](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnisotropicTable.lean) are checked by kernel reduction.

### Finding a third site

Since $C\in R$ is nonzero and $R\cap V=0$, choose a reading killing $V$ and detecting $C$ with as few nonzero radial readings as possible. It must see a radial column in the class of $i$. Indeed the [parity calculation](../normal) restricts to that class, which stays closed under matching at every sign centre. If the reading killed its radial columns too, the shifts $\pm v_i$ would give just one uncancelled site for a suitable label. See [the class lemma](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnisotropicClass.lean).

A detected radial column in this class cannot be in a pair. The radial dual for that pair kills its polar square, which is $C$, so subtracting a multiple would reduce the support. Thus a singleton $k$ occurs. Its radial dual must detect $C$ by the same subtraction argument. Scale it to obtain a [reading](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnisotropicWitness.lean) $\mu$ killing $V$ and all $A_\ell$ except $A_k$, with $\mu C=\mu Z=1$.

### Three incompatible shifts

Let $w=v_i+y e v_j$ for $y=0,1,-1$. At $c\pm w$ take radial readings $\pm\mu$. Use vertical readings $\beta$ and $\beta+\mu$ in turn. All sites outside $i,j,k$ cancel from the two parity comparisons. Write $a_0=\mu A_k\ne0$. For vertical reading $\beta+b_0\mu$, let $z=(\beta+b_0\mu)H(w,v_k)$. At the two centres, with sign $\sigma=\pm1$, the comparison has the following form for some $p,q,r$ independent of $b_0$.

| Site | Label | Count it when |
|---|---|---|
| $i$ | $p+\sigma(1+y)$ | $1+\sigma b_0(1+y)\ne0$ |
| $j$ | $q+\sigma y(1+y)$ | $1+\sigma b_0(1+y)\ne0$ |
| $k$ | $r+\sigma a_0$ | $z\ne0$ |

[Counting both nonzero labels](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnisotropicActivity.lean) for $b_0=0,1$ forces the value of $z$ for $b_0=0$ to vanish exactly when $y\ne0$. Yet $\beta H(w,v_k)$ is affine in $y$. It cannot vanish at both signs and be nonzero at zero. This rules out the original pair.

## Checks

The [audit](../../AnisotropicAudit.lean) covers the general proof. From this directory `python3 -B ../kernels/export.py anisotropic` prints the Mathlib-only proof. The independent [finite test](checks.py) counts labels directly. It finds 0 possible affine functions with both comparisons, 2 with the first alone and 9 with the second alone.

Running `python3 -B checks.py` also checks every one-letter output row space. Constants and injective output changes preserve the observations, so it suffices to enumerate subspaces of the five coefficients of $t,y,t^2,ty,y^2$. Of 2,664 spaces, five separate with the stated rank bound. Three give two legal values with zero linear term and two give four legal values with a vertical linear term.
