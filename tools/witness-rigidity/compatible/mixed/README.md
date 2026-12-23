# Removing every nonzero vertical square

For the [ternary separation question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2), write $(t_i,y_i)=(a_i+b_i,a_i)$. A word is legal when $t_i=0$ implies $y_i=0$ at every site. Let $P(x)=d+Lx+B(x,x)$ take disjoint values on legal and illegal words. Put $H=B+B^\top$ and $J_c=L+H(c,-)$. Assume that $\operatorname{rank}J_c\le m$ whenever all $t_i\ne0$. At these centres [the rank is exactly $m$](../quadratic). The output dimension is arbitrary.

Let $v_i$ increase $y_i$ by one with the sum fixed. Put $E_{ij}=H(v_i,v_j)$, so $E_{ii}=-B(v_i,v_i)$. Let $S$ contain exactly the sites with $E_{ii}=0$ and let $s=|S|$. Write $N$ for the number of legal outputs and $R$ for the number when all letters outside $S$ are set to zero.

**[Theorem](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/MixedPairs.lean).** We have
$$
N=2^{m-s}R.
$$
The restricted separator still has minimum rank at its sign centres. Every mixed term involving a site outside $S$ vanishes. If $E_{ij}=0$ for all distinct $i,j$ in $S$, then $N=2^{m+s}$.

The [previous classification](../curved) assumed $S$ empty. The new assertion allows any mixture of the two kinds of square. It reduces the lower bound at minimum rank to maps with all vertical squares zero. The [three-site argument](../rank) now rules out interactions among those sites too.

## Why mixed pairs are impossible

At a sign centre $c$, let $u_i$ retain only the letter at $i$. Set $A_i=J_cu_i$, $D_i=J_cv_i$. By [matching](../quadratic), a site with both columns nonzero has a unique partner with equal radial column and proportional vertical column. Distinct nonzero column directions form a basis of the derivative image.

Suppose $i,j$ are paired with $C=E_{ii}\ne0$ and $E_{jj}=0$. Put $Z=E_{ij}$. Let $\alpha,\beta$ read the coordinates of $A_i,D_i$ respectively, vanishing on all outside columns. The [paired comparisons](../twins) with one additional comparison give
$$
\alpha C=\alpha Z=\beta Z=0,\qquad b=\beta C\ne0.
$$
Indeed the remaining scalar alternative would put $C$ in both the radial and vertical spans, whose intersection is zero. This is proved in `MixedFrame`.

For $w=xv_i+yv_j$ and $\sigma=\pm1$ label site $k$ by $\sigma(\alpha,\beta) A_k(c+\sigma w)$, counting it if a chosen linear reading $\nu$ detects $D_k(c+\sigma w)$. Each nonzero label occurs evenly by matching. For an outside site the two labels coincide and vary linearly with $(x,y)$. An odd contribution requires **both** $\nu D_k\ne0$ and $\nu H(w,v_k)\ne0$.

1. Set $x=b$ and $\nu=\beta$. Only $i+$ and $j\pm$ contribute. Their labels have the form $p(y)+(1,b)$ and $q(y)\pm(1,0)$ with $p,q$ affine in $y$. The last two labels are distinct, so one is zero and the other equals the first. Consequently $p_2=-b$, $q_2=0$, and $p_1+1,q_1$ never vanish. Both functions $p,q$ are constant. Call the two labels at $i$ for opposite signs $U,V$ respectively. Both are nonzero, with $U_2=0$ and $V_2\ne0$.
2. Suppose $Z\ne0$. As $\beta Z=0$, there is a reading $\nu$ killing $D_i$ and detecting $Z$ which sees at most two outside vertical columns. This uses the [sparse reading argument](../anisotropic). At $(x,y)=(0,1)$ the two opposite labels $(\pm1,0)$ at $i$ require both outside sites, fixing their slopes in $y$. Return to $x=b$. The $j$ labels supply $U$ once and zero once. The $i$ labels both count at the two values with $b\nu C+y\nu Z\ne0$. Thus the outside sites must supply $V$ twice at distinct heights and $U$ at the third. Each has a constant second coordinate and a nonzero first slope. Both would need a nonzero second coordinate, leaving no supplier for $U$. Hence $Z=0$.
3. Shift the centre by $-bv_i$. Now $D_j$ is unchanged, $\beta D'_i=0$ and $A'_i\ne0$ by the label $V$. If $D'_i=0$, the positive shift still pairs $i,j$. Summing their radial differences over all three shifts gives $-C$ at the negative shift alone. It lies in both column spans, impossible. Thus $i$ has a new partner $k$.
4. If $E_{kk}=0$, step 2 for the new pair gives $E_{ik}=0$. Then $D_k$ is unchanged. Its old coordinate reading kills $D_i$ and detects $C$ since $D_k$ is proportional to $D_i-bC$. At $(b,0)$ the two labels $U,V$ need distinct suppliers. At most two sites can contribute and $k$ cannot, since $E_{ik}=0$. If instead $E_{kk}\ne0$, [the square comparison](../twins) gives $E_{kk}=C$. At the new centre $C$ lies in the vertical span. The [two readings](../anisotropic) force $E_{ik}=-e C$ for $D'_k=eD'_i$. This contradicts $\beta D_k=\beta D'_k=0$ and $\beta C\ne0$.

## From equal squares to deletion

Each nonzero square class is now closed under matching. The [line argument](../curved) applies separately to it, giving $D_i\in\langle C\rangle$ whenever $C=E_{ii}\ne0$. Average over the two signs at $i$ with first entry zero. The same inclusion holds when the letter at $i$ is zero and all other sums are nonzero. A nonzero $D_i$ there would give a collision with one of the illegal shifts $\pm v_i$. Thus $D_i=0$ on these backgrounds. Varying another first entry gives $E_{ij}=0$. Any partner would now force $E_{ij}=-eC\ne0$ by the two readings, a contradiction.

So each such site is [quiet](../detach) and splits off at a cost of two. To see the rank assertion, extend a remaining sign centre to one on the full word. The deleted sites are singletons in the matching basis. The remaining columns lie in the span of the remaining basis vectors, and deletion leaves their derivatives unchanged. [The restriction lemma](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/MixedResidue.lean) also allows deleting **all** quiet sites. Then every remaining site is paired at some centre.

## Checks and scope

Run `python3 -B checks.py` for independent finite checks. Six of 243 scalar choices satisfy the three-label parity test. Allowing arbitrary intercepts, 204 choices can supply the first required label, 24 supply two, and none supply all three.

The two-site map $(y^2-t^2,s^2+s,(1+s)z,e yz)$ in coordinates $(t,y),(s,z)$ separates for every trit $e$. Its restriction to the second site gives four legal values. With $e=0$ it has rank two on sign centres and eight legal values. Either nonzero $e$ gives ranks two and three and fourteen legal values. Thus dropping the rank condition can break the factorization even for two sites.

See [the Lean audit](../../MixedPairsAudit.lean). Run `python3 -B ../kernels/export.py mixed` here for a standalone Lean source with Mathlib imports.
