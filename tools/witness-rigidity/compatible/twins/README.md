# Distinct nonzero squares suffice

In the [ternary separation problem](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2) write $P=d+L+B(x,x)$, $H=B+B^{\mathsf T}$ and $J_c=L+H(c,-)$. For letter $(a_i,b_i)$ put $t_i=a_i+b_i$ and $y_i=a_i$. The vertical direction $v_i$ increases $y_i$ by one at fixed $t_i$. Write $C_i=B(v_i,v_i)$.

Assume $P$ separates legal and illegal words and $\operatorname{rank}J_c\le m$ at every centre with all $t_i\ne0$. Output dimension is unrestricted.

**The $C_i$ are independent exactly when they are pairwise distinct and nonzero.** In that case the legal image has exactly $2^m$ values, $L=0$, and for some trits $s_i$ the entire map has the form

$$
P(x)=d+\sum_i\big((y_i-s_i t_i)^2-t_i^2\big)C_i .
$$

See the [equivalence](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwinsBasis.lean) and [full statement](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwinsPairs.lean). This replaces the linear independence hypothesis in the [common subspace result](../normal) by equality and zero tests. In particular a candidate with nonzero distinct but dependent squares must fail separation or the rank condition. The statement says nothing against such dependencies for arbitrary vector families. The cases with a repeated square, a zero square or excess derivative rank remain outside this criterion.

## What a matched pair forces

At a sign centre let $u_i$ be the word retaining only letter $i$ and put $A_i=J_c u_i$, $D_i=J_c v_i$. The [matching theorem](../quadratic) partitions sites into singletons with one nonzero column, and pairs with equal nonzero $A$ and proportional nonzero $D$. One radial and one vertical vector from each pair, together with the singleton columns, form a basis of the derivative image.

[The new local conclusion](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwinsRelation.lean) is
$$
i,j\ \text{paired at even one centre}\quad\Longrightarrow\quad
C_i=C_j\quad\text{or}\quad C_i=0\quad\text{or}\quad C_j=0.
$$

Thus with distinct nonzero squares every site is a singleton at every sign centre. Moving the centre by $0,v_i,-v_i$ gives three vertical columns $D_i,D_i-C_i,D_i+C_i$. The three corresponding radial columns sum to $C_i$, and each vanishes wherever the vertical column is nonzero. Consequently one vertical column vanishes, and at that point the radial column is $C_i$. At the other points the vertical columns are $\pm C_i$. The derivative basis therefore already gives independence. The [common subspace classification](../normal) finishes the proof.

## Checking a pair in arbitrary dimension

Write $a=A_i=A_j$, $b=D_i$ and $D_j=e b$ with $e=\pm1$. Use $v_i,e v_j$ as the two vertical directions. For any linear reading $f$ put
$$
U(f)=\big(f H(v_i,v_i),\, f H(v_j,v_j),\, e f H(v_i,v_j)\big).
$$
The first two entries are the readings of $-C_i,-C_j$.

Take a reading $\mu$ killing the other radial columns and a reading $\nu$ killing the other vertical columns. For the centres $c\pm(xv_i+ye v_j)$, read the radial columns with $\pm\mu$ and the vertical columns with $\nu$. At each centre, each nonzero radial label has even multiplicity among sites with nonzero vertical reading. This follows by matching. In the combined parity count, the sites outside the pair cancel. Their signed radial readings coincide and their vertical readings are opposites.

Put $m_0=\mu a$, $n_0=\nu b$, $u=U(\mu)$, $v=U(\nu)$. For $\sigma=\pm1$ the two remaining radial labels and their activation conditions are

| Site | Label | Count it when |
|---|---|---|
| $i$ | $\sigma(m_0+x(xu_1+yu_3))+px+qy$ | $n_0+\sigma(xv_1+yv_3)\ne0$ |
| $j$ | $\sigma(m_0+y(xu_3+yu_2))+rx+sy$ | $n_0+\sigma(xv_3+yv_2)\ne0$ |

Call this comparison successful if some $p,q,r,s$ give even multiplicities for both nonzero labels for every $x,y$. The [plane lemma](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwinsPlane.lean) gives success because the terms linear in the shift have exactly these four coefficients. Opposite shifts repeat the check, so four directions suffice.

Choose readings $\alpha,\beta$ dual to $a,b$ and zero on the other basis vectors. Set $A=U(\alpha)$, $B'=U(\beta)$. Use the four comparisons
$$
(\alpha,\alpha),\quad(\beta,\alpha),\quad
(\alpha+\beta,\alpha+\beta),\quad(\alpha,\alpha+\beta).
$$
The [finite lemma](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwinsTable.lean) selects one common relation for any further triple $W$.

* If the first two entries agree in both $A$ and $B'$, require $W_1=W_2$.
* Otherwise, if both first entries vanish, require $W_1=0$.
* In the remaining case require $W_2=0$.

For $f$ killing the radial span, take $W=U(f)$ and use $(f,\beta)$. For $f$ killing the vertical span, use $(\alpha,f)$ and $(\alpha\pm\beta,f)$. The same relation holds for all such $f$. Consequently the corresponding vector $C_i-C_j$, $C_i$ or $C_j$ lies in both spans. The spans are disjoint, proving the local conclusion.

## Verification

The Lean kernel checks the scalar calculation by reduction. The [audit](../../TwinsAudit.lean) covers the vector argument as well. Run `python3 -B ../kernels/export.py twins` here for a Mathlib-only proof.

[checks.py](checks.py) separately counts the labels directly on all nine shifts. Just 10 of 729 pairs of triples pass all four comparisons. Omitting one comparison at a time admits 150, 552, 40 and 148 violating triples $(A,B',W)$ respectively. These are counterexamples to the reduced scalar tests. They need not arise from actual separators.
