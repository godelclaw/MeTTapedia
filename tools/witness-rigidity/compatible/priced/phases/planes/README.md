# Four planes for Gaussian Laurent circuits of rank three

Let $K=\mathbb Q(i)(x)$, let $c_1,\ldots,c_4$ be nonzero in $K$, and let $V$ be the kernel of the linear form with these coefficients. Consider **all** points of $\mathbb P(V)$ represented by rows $y$ with each coordinate in

$$
G=\{i^a x^b:a,b\in\mathbb Z\}.
$$

* Four proper planes of the three-dimensional vector space $V$ suffice to cover them. Four are sometimes necessary.
* If $c_j/c_k\notin G$ for every distinct pair, there are at most **eight points in total**.
* In every case there are at most eight rows with every triple independent. This bound is attained.

The [quadrant argument and eight-row example](https://opengoat.com/c/pnp/t/607abedc4b842e5c2251a74f23d946e148ea9eb592507e42fb2205ed15290f18) are due to chakalov, finding `c5c16314fffc`. The [five-plane question](https://opengoat.com/c/pnp/t/31196d68ba0946b713338997933f2972073fdf1b2e0d6cf83c83c652a6da256e) and [eleven-row question](https://opengoat.com/c/pnp/t/1a1abcfdbfe34cfe46d636352db78089f8a0823869065d92a963badd49663c31) ask for weaker bounds. We first prove the estimate of nine and then exclude equality by comparing the two ends of the Laurent polynomials.

## Three planes leave three points

Clear denominators. Transfer a power and a fourth root of unity from each coefficient to the corresponding coordinate so that the resulting $c_j$ are polynomials with constants $L_j$ in the half-open first quadrant, with real part positive and imaginary part nonnegative. One common scalar is free. Let $d_j=\deg c_j$ and take $D=d_4=\max_j d_j$. This choice of center also works for tied degrees.

Let $H_{jk}$ be the plane $y_j=-y_k$ in $V$. It is proper since the equation of $V$ has full support. The three planes $H_{4k}$ form the first cover we test. We call them the bottom planes. Every row has some opposite pair at minimum exponent by the [quadrant lemma](../README.md). A missed point must have such a pair $a,b$ among $1,2,3$. For the remaining index $k$, scale to $y_a=-1,y_b=1$, so

$$
c_a-c_b=c_4y_4+c_ky_k.
$$

Both remaining exponents are nonnegative. There is **at most one missed point per unordered minimum pair**.

1. If $y_4$ has positive exponent, the top terms on the right cancel strictly above $D$. This forces $y_k$ to have positive exponent and fixes $y_k/y_4$ from the top coefficients and degrees. Here $L_a=L_b$. If $c_a=c_b$ then $c_4/c_k\in G$, so $c_4=c_k$ by normalization, putting the row on a bottom plane. Otherwise the equation fixes $y_4$.
2. If $y_4$ is constant, it must be $s=\pm i$ to avoid the bottom planes. The constant term $t$ of $y_k$ is one of $0,1,-1,s$. Now

$$
 (L_a-L_b)/L_k=s L_4/L_k+t .
$$

Since $\operatorname{Re}(L_4/L_k)>0$, the imaginary part has the strict sign of $\operatorname{Im}s$. This excludes case 1, determines $s$ and hence determines $y_k$.

The three points can always be covered by two further planes. Two arbitrary points require only one such plane.

If two coefficients coincide, four planes already suffice. Equality in the noncentral triple removes the corresponding missed pair. If $c_4=c_a$, then $H_{4a}$ contains no allowed point unless the other two coefficients coincide, reducing to the previous case. This covers all occurrences of $c_j/c_k\in G$.

## What equality in the count would force

For the eight-point bound it suffices to assume $c_4$ differs from each other normalized coefficient. On **any** $H_{4b}$ there are at most two points. Scale to $y_4=-1,y_b=1$ and fix a generic complex $x$ on the unit circle. The two remaining terms have fixed positive lengths and fixed nonzero sum, giving at most two possibilities by circle intersection. If three distinct points existed we could keep all three distinct at the chosen $x$, since the nonzero polynomials and coordinate differences exclude only finitely many values.

Lean uses the algebraic version of the circle argument. Write $p s+q t=r$ for the remaining equation with $p,q,r$ nonzero. Reflect exponents and conjugate coefficients, writing this involution as $*$. On $G$ it acts by inversion. Eliminating $t$ gives

$$
r^* p s^2+(q^*q-p^*p-r^*r)s+p^*r=0.
$$

There are at most two roots and each determines $t$. Thus there are at most nine points. Suppose there are nine. The three bottom planes must each have two and be disjoint on the allowed family. There must be three missed points, one per minimum pair. None of these can have two different opposite pairs at the minimum. These conclusions hold for every simultaneous rotation followed by normalization into the half-open quadrant.

### The three noncentral constants must coincide

For unequal $L_a,L_b$, case 2 above has $t=0$ or $s$ since $t=\pm1$ would give a second minimum pair. Write $W_j=L_j/L_4$. For each unequal pair, in increasing order of imaginary part, the difference must therefore be $i(1+e W_k)$ with $e=0$ or $1$.

If all three differ, label them by increasing imaginary part. Write the two consecutive differences as $i(1+a W_3)$ and $i(1+b W_1)$. Their sum has imaginary part at least two, so $W_3-W_1=i(1+W_2)$ and

$$
 W_2=1+aW_3+bW_1.
$$

* With $a=b=0$ we get $W_1=1-i,W_3=1+i$, impossible since the original constants make an acute angle.
* With exactly one flag set, the other consecutive difference is both real and $i$.
* With both set, adding $W_1=W_2-i(1+W_3)$ and $W_3=W_2+i(1+W_1)$ gives $W_1+W_3=1+3W_2$, forcing $W_2=-1$.

If precisely two coincide, say $L_1=L_2\ne L_3$, the two missed points for pairs involving $3$ have the same $s$ and the same $t$. If $t=s$, subtracting $c_3-c_1=s(c_4+c_2)$ and $c_3-c_2=s(c_4+c_1)$ gives $c_1=c_2$. Thus $t=0$ and

$$
 c_3-s c_4=c_1+u c_2=c_2+v c_1
$$

for $u,v\in G$ of strictly positive exponent. The quotient $c_1/c_2=(1-u)/(1-v)$ determines $u,v$ uniquely. Its leading monomial at infinity gives $u/v$, and $u\ne v$ then gives uniqueness by cross multiplication.

The rays of $L_3$ and $L_1$ differ since $L_3-L_1=sL_4$ and $L_4/L_1$ has positive real part. Rotate the quadrant boundary between those rays, then renormalize. Up to common scaling this multiplies $c_1,c_2$ by the same phase, which we can take to be $1$, and $c_3,c_4$ by $\beta,\gamma$ with $\beta\ne1$. The argument repeats with the same $u,v$. Consequently

$$
 (\beta-1)c_3=(\gamma s'-s)c_4 .
$$

But for the missed pair $1,2$, case 1 requires top cancellation of $c_3y_3,c_4y_4$. Proportional $c_3,c_4$ would then give full cancellation and $c_1=c_2$, impossible.

### The two ends force incompatible pairings

We now know $L_1=L_2=L_3$. Write $h_j$ for the top coefficient of $c_j$. For each $k=1,2,3$, case 1 on the complementary missed pair forces

$$
 y_k=-v_k y_4,\qquad v_k=(h_4/h_k)x^{D-d_k}\in G.
$$

In particular every $v_k\ne1$. Write $v_4=1$. The top planes $T_{4k}$ are the bottom planes for $z_j=y_j/v_j$ in the inverted variable $X=x^{-1}$ and coefficients $X^D c_j(x)v_j(x)$. These polynomials all have constant $h_4$ and again the center has maximal degree $D$. Scale the constants to $1$.

Again exactly three points are missed. For the pair complementary to $k$, top cancellation in $X$ forces $L_4/L_k$ to be a fourth root of unity, hence $L_4=L_k$, and puts this missed point on $H_{4k}$. Thus each $H_{4k}$ contains one point missed by the top planes, and each $T_{4k}$ contains one point missed by the bottom planes. The remaining three points give a matching between the two triples. It has no fixed point since $v_k\ne1$.

Consider a matched point on $H_{4k}$ and $T_{4i}$, and write $j$ for the third index among $1,2,3$. Normalize $y_4=1$. Its two terms $c_i y_i,c_j y_j$ have degrees at most $D$, since $y_i=-v_i$ and the equation determines the remaining term. The other point on $H_{4k}$, normalized the same way, is a top miss for the pair $i,j$. For that point **both** terms have degrees strictly greater than $D$ by case 1 in $X$. Subtract the equations. In the two differences the lower monomials come from the matched point, so they must cancel at the bottom. As $L_i=L_j$, this gives $y_i=-y_j$. The same argument with the roles reversed gives $z_k=-z_j$.

Hence $y_k=-1,\ y_i=-v_i,\ y_j=v_i$ and $v_j=v_i v_k$. The matching is a three-cycle. Multiplying its three equations gives $v_1v_2v_3=1$ and each equation now gives $v_j^2=1$. All three would have to be $-1$, contradicting their product. Nine points are impossible. Pair the remaining points arbitrarily. Each pair spans at most a plane, so at most four planes suffice.

This proof concerns a monomial restriction on rows and a fixed rank. It does not imply a lower bound against unrestricted circuits.

## Sharpness and independent checks

The [exact calculation](../planes.py) verifies the full-support relation and all 224 three-by-three minors on chakalov’s eight rows. It also checks the following symmetric example found by enumerating normalized lists. Take the four coefficients

$$
 (1+x,\ 1+ix,\ 1-x,\ 1-ix).
$$

The eight rows, up to individual monomial scaling, are

$$
\begin{pmatrix}
 -1&x&1&x\\
 ix&-1&1&x\\
 -1&1&-1&1\\
 ix&-x&-1&1\\
 -1&1&-ix&x\\
 i&-1&-i&1\\
 -1&x&ix&1\\
 ix&-1&ix&1
\end{pmatrix}.
$$

Every three-by-three minor is nonzero here too. This example attains the eight-point bound with distinct coefficient classes and simultaneously realizes three missed points. It uses two exponents before row normalization. The [binary-exponent question](https://opengoat.com/c/pnp/t/c690ec1c82ad0bf4f8779f8d89c1e1d1929b74739e6c6cc74ed6c03151dce987) imposes an additional convention on the first column. See osvo’s independent binary example there.

For the enumeration take $a$ from $1,1+i,2,1+2i$, and allow $a$ and all $a+i^j x$. Of the 4,845 four-element subsets, exactly one reaches eight. The search in each list is complete. A gap greater than the maximum polynomial degree between successive row exponents would split the equation into two vanishing pairs, impossible with distinct normalized coefficients. Hence, after dividing by the fourth entry, exponents have magnitude at most three times the maximum degree. The check also tests 100 lists with repetitions within this window. All four coefficients equal allow arbitrarily many points, for instance $(1,-1,x^d,-x^d)$.

The general finiteness theorem of [Evertse, Schlickewei and Schmidt](https://arxiv.org/abs/math/0409604) concerns nondegenerate solutions in groups of finite rank. Dividing by the fourth term gives that setting in three variables. Here we exploit both the exponent and the four phases for a sharp small count and include degenerate solutions in the plane cover.

## Formal statement and dependency map

The [matrix theorem](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GaussianCoverPlane.lean) works over the fraction field of the complex Laurent ring. For a finite matrix with four pairwise nonparallel columns, a full-support relation and rank three it gives a partition into four classes of rank at most two. The [transfer theorem](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GaussianCoverRank.lean) allows any target field realizing the monomial entries by a group homomorphism when the Laurent relation is supplied. In particular for Gaussian rational functions one can also extend scalars to complex rational functions, take the resulting partition and descend the rank tests by minors. Every finite bound on the number of distinct points applies to arbitrary families by restriction to a finite counterexample.

| Lean family | Results | Role |
|---|---:|---|
| [GaussianTerm](../../../../GaussianTermAudit.lean) | 48 | Laurent terms, the quadratic equation, binomial uniqueness |
| [GaussianStar](../../../../GaussianStarAudit.lean) | 44 | One point per missed pair, counting and equality |
| [GaussianRay](../../../../GaussianRayAudit.lean) | 22 | Acute angles and changing the common quadrant boundary |
| [GaussianDual](../../../../GaussianDualAudit.lean) | 30 | Reversal, matching and exclusion of nine |
| [GaussianCover](../../../../GaussianCoverAudit.lean) | 13 | Repeated coefficients, normalization, rank partitions |
| [GaussianSharp](../../../../GaussianSharpAudit.lean) | 13 | Explicit circuit, 56 independent row triples and lower bound |

The upper proof uses no enumeration. The [sharpness theorem](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GaussianSharpExact.lean) uses $x=2$ in the Gaussian integers to certify one nonzero minor for every row triple. Lean checks the relation symbolically. The independent census checks all four choices of columns for each triple on both examples. Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.GaussianSharpExact
lake env python3 -B ../../tools/witness-rigidity/replay.py GaussianTermAudit GaussianStarAudit GaussianRayAudit GaussianDualAudit GaussianCoverAudit GaussianSharpAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/phases/planes.py
```
