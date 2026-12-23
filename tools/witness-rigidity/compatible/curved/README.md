# Classification from nonzero vertical squares

At minimum sign-centre derivative rank, **every vertical square being nonzero forces all the squares to be independent**. This removes both the distinctness assumption in [the paired comparison](../twins) and the two-site nonvanishing assumption in [the vertical test](../anisotropic).

For the [ternary separation question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2), write $(t_i,y_i)=(a_i+b_i,a_i)$, so legality means $t_i=0$ implies $y_i=0$. Let $v_i$ increase $y_i$ by one at fixed $t_i$. Put $P(x)=d+Lx+B(x,x)$, $H(u,v)=B(u,v)+B(v,u)$ and $J_c=L+H(c,-)$.

Assume $P$ separates legal from illegal words, and $\operatorname{rank}J_c\le m$ at every centre with all $t_i\ne0$. Let $w_i=B(v_i,v_i)$. Output dimension is unrestricted.

**Theorem.** If $w_i\ne0$ for all $i$, then $L=0$, the $w_i$ are independent and for suitable trits $s_i$
$$
P(x)=d+\sum_i \big((y_i-s_i t_i)^2-t_i^2\big)w_i .
$$
There are exactly $2^m$ legal values. Conversely, $L=0$ implies every $w_i$ is nonzero by comparison of $v_i$ with zero.

See the [equivalence](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CurvedOrigin.lean) and [full statement](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CurvedPairs.lean). A hypothetical counterexample to the lower bound must therefore have excess derivative rank somewhere or at least one zero vertical square. The theorem leaves the general lower bound open.

## Why a shift in the opposite direction matters

At a sign centre $c$, let $u_i$ retain only the centre letter at site $i$. Use the radial and vertical columns $A_i=J_cu_i$, $D_i=J_cv_i$ and their spans $R,V$. Write $E_{ij}=H(v_i,v_j)$, so $E_{ii}=-w_i$. By [matching](../quadratic), one vector per nonzero column direction forms a basis, with $R\cap V=0$. Every site with both columns nonzero belongs to a pair with equal radial columns and proportional vertical ones.

Consider a matched pair $i,j$, writing $b=D_i$, $D_j=e b$ with $e=\pm1$. By [the paired comparison](../twins), $E_{ii}=E_{jj}=C\ne0$. A pair with $E_{ij}\ne-e C$ has $C\in R$ by [the two readings](../anisotropic). Thus if $C\in V$ we must have $E_{ij}=-e C$.

First consider the relation $E_{ij}=-e C$, regardless of where $C$ lies. We show $b$ belongs to the line spanned by $C$. Suppose $b,C$ are independent. At $c+t v_i$ for $t=\pm1$ the vertical columns of $i,j$ are
$$
b+t C,\qquad e(b-t C).
$$
They span a plane containing $C$. At either new centre $C$ therefore belongs to the vertical span.

* If the new radial column of $i$ is nonzero, there must be a partner $k$ with vertical column $f(b+t C)$, $f=\pm1$. The preceding implication gives $E_{ik}=-f C$.
* Move again by $t v_i$. This reaches $c-t v_i$ in characteristic three. The new vertical column at $k$ is $fb$. Together with the columns of $i,j$ we now have **three distinct directions in a plane**. This contradicts independence of the representatives.

Thus the radial column at $i$ vanishes after both shifts. Its three values sum to $-C$, so $A_i=-C$ at the original centre. The same implication applies to every such pair with transverse $b,C$.

If the radial column of $j$ is nonzero after either shift, $j$ then has a partner. At that centre $C$ is in the vertical span, so the partner satisfies the same polar relation. The vertical column at $j$ is transverse to $C$. The implication just proved forces its radial column to equal $-C$, contradicting disjointness of the spans. Thus the radial column of $j$ also vanishes after both shifts. Its three values sum to zero since it varies affinely in the displacement at $i$. This contradicts the original pairing. See [the opposite shift](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CurvedTransverse.lean) and [the other site](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CurvedNeighbor.lean).

## Returning to the radial case

The previous argument implies $C\in V$ for any pair satisfying $E_{ij}=-e C$, since $b$ is nonzero on the line of $C$. If instead a pair has $C\in R$, **every pair in the same square class at that centre** must violate the polar relation. This is precisely where the proof can use the [singleton argument](../anisotropic). It only needs the class to stay closed under matching at each centre and the failure of the relation for those pairs at the original centre. Closure follows from nonvanishing of the squares and the paired comparison. The contradictory singleton activations exclude this case.

Consequently every matched site has its vertical column on its square line. This extends to every site. If $D_i$ lay off that line at any sign centre, it would stay off after both shifts at $i$. All three radial columns would have to vanish. Their sum is $-E_{ii}\ne0$. This proves [the line constraint](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CurvedMatched.lean).

Finally $J_cv_i+J_{-c}v_i=-Lv_i$, so $Lv_i$ is on the same line. Either nonzero multiple of $w_i$ would identify zero with one of $\pm v_i$. Thus $Lv_i=0$ for every $i$ and the [vertical test](../anisotropic) completes the classification.

## Boundary checks

Dropping the rank hypothesis permits repeated squares. For two letters $(t,y),(s,z)$ the map
$$
(t^2+s^2,\ y^2+z^2,\ ty+sz)
$$
separates. The first entry counts nonzero sums. When exactly one sum is nonzero the square of the third entry recovers the square of the corresponding first entry of the original letter, leaving the other square by subtraction. When both sums vanish the second entry detects the zero vector. This map has ten legal outputs and sign-centre ranks two and three.

Replacing the second reading by $(y-z)^2$ and appending $y+z$ also separates. Now the vertical quadratic has a nonzero zero at $y=z=1$, and the linear term matters. This example has twenty legal outputs and ranks two through four. In each example every nonzero output vector occurs as a legal versus illegal difference up to sign. No further linear compression preserves separation. A zero square can also matter at minimum rank, as the [one-letter checks](../anisotropic) show.

Run `python3 -B checks.py` to check the examples and their forbidden differences. The [Lean audit](../../CurvedAudit.lean) covers the general result. Run `python3 -B ../kernels/export.py curved` here for the Mathlib-only proof.
