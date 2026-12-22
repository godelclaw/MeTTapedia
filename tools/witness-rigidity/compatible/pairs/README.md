# Counting both coordinates of an output pair

Consider the [ternary separation question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2). The map $P(p)=b+Lp+B(p,p)$ separates legal words on $m$ sites from illegal ones. Let $A$ be the set of outputs on legal words and $N=|A|$. The target is $N\ge2^m$. See the [definitions and the matching theorem](../quadratic).

Write $J=L+B(c,-)+B(-,c)$ at a centre $c$ whose letter sums are all nonzero. Its rank is $a$. The two axes at site $i$ are the letter $c_i$ and $(1,-1)$ supported at $i$ alone. The following is [Tally.estimate](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TallyEstimate.lean).

Choose one axis $v_i$ at each of $k$ distinct sites such that

* $Jv_i=0$,
* $B(v_i,v_j)+B(v_j,v_i)=0$ whenever $i\ne j$ in this selection,
* the $k$ vectors $B(v_i,v_i)$ are linearly independent.

Then $m\le a\le 2m-k$ and

$$
W=3^{2m-a-k}\,4^k\,5^{a-m},\qquad
N^2\ge W,\qquad N^2+2^k\ge W+N.
$$

In particular $W\ge4^m$ gives the target. Each qualifying square multiplies the derivative count by $4/3$. The choice may depend on the centre. There is no requirement on interactions with directions outside the selection.

At $k=0$ the inequalities recover the Jacobian estimate in OpenGoat contribution `409cac8ba66d`. Its proof supplies the independent transversal used here. On the [parent question](https://opengoat.com/c/pnp/t/bc4708d0085543ff8b643573a64009fc47355fb1824a7334ad85d9600a9d9f58), contribution `454258075d37` reports a stronger **unconditional** estimate using paths and polar kernels, $N\ge3^{m(\sqrt{17}-3)/2}$ on the unsliced problem. Our result is a separate, local test. It can reach the sharp value, but we have no proof that every map admits a sufficiently large selection.

## Why the extra information is available

Consider the ordered pair $(P(c+u),P(c-u))$. Its second entry minus its first is $Ju$ over the ternary field. The first entry is $P(c)+Ju+B(u,u)$. If one keeps only the difference, variation in $B(u,u)$ goes uncounted.

Take one independent derivative column per site and extend to a basis of the range from the other columns. This uses $a-m$ sites twice. The $k$ selected zero columns cannot belong to this basis. Every displacement along either axis at each site gives two legal endpoints. Count derivative labels as follows.

| Site | Choices in the basis | Extra values for a fixed choice | Sum |
|---|---|---|---:|
| Two independent columns | The union of two ternary axes | One each | 5 |
| One column and a selected square | Three coefficients | Two at zero, one at each nonzero coefficient | 4 |
| One other column | Three coefficients | One each | 3 |

The last column multiplies across sites. The middle column needs proof because the first endpoint is a **single vector**, possibly mixing all the sites. For a fixed derivative label let $R$ be the selected sites with zero coefficient. At those sites vary the displacement by $\sum_{i\in R}t_i v_i$. The derivative stays fixed and both endpoints stay legal. The first output has form

$$
p+\sum_{i\in R} t_i u_i+\sum_{i\in R} t_i^2 B(v_i,v_i).
$$

All the $u_i$ are unrestricted. The theorem below gives at least $2^{|R|}$ different first entries even with these interactions. Different labels use disjoint pairs, proving $W\le N^2$. The zero label was charged $2^k$ pairs. Replace those by the entire diagonal of $N$ pairs to get the second inequality.

## A finite-field image theorem

For a map $f:\mathbb F_q^n\to Y$, consider any scalar functions of the observed value. Suppose $n$ such functions pull back to $x_i^{d_i}$ plus terms of total degree strictly below $d_i$, with $d_i>0$. Then

$$
|\operatorname{im} f|\ \ge\ \prod_{i=1}^n\left(1+\left\lfloor\frac{q-1}{d_i}\right\rfloor\right).
$$

More generally, products of tests suffice whenever their leading monomials have distinct exponent vectors inside $[0,q-1]^n$. This is an application of the standard monomial independence argument over finite fields. Our [Lean development](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TopRectangle.lean) treats the tests as observations. They can be arbitrary functions on the output space.

In a linear relation take an exponent $e$ of greatest total weight among the nonzero coefficients. Multiply by $\prod_i x_i^{q-1-e_i}$ and sum over the grid. Lower terms vanish by the finite-field sum used in Chevalley–Warning, implemented by Mathlib's `MvPolynomial.sum_eval_eq_zero`. Every other chosen monomial undershoots $e$ in some coordinate and vanishes in that sum. The chosen term contributes $(-1)^n$ times its coefficient. Independence proves the claim. For the ternary application, project the independent vectors of the squares onto their coordinates and take all squarefree products.

Orthogonality between the selected axes has content. With $u=x+z$ and $v=y+z$, the map $(u^2,v^2,uv)$ on three trits has independent square coefficients but only five values, below eight. The mixed terms prevent this application of the theorem.

## A mixed family where the rank estimate falls short

Write $x_i=a_i+b_i$, $y_i=a_i$, $q_i=y_i^2-x_i^2$. For $m\ge5$ put

$$
u=y_1+y_2+y_3,\quad v=y_1-y_2,\qquad
P=(u,v,(q_i+uv)_{i=1}^m).
$$

The output recovers each $q_i$ by subtraction and hence decides legality. The Jacobian has rank $m+2$ at **every** sign centre. Subtract the differential of $uv$ using the first two outputs. Each mark has nonzero horizontal derivative at its own site, and the two vertical readings are independent. At $x_i=1,y_i=0$, take the last $m-3$ vertical axes. Their squares are distinct coordinate vectors. Thus

$$
W=3\cdot 4^{m-3}\cdot 5^2=\frac{75}{64}4^m.
$$

The rank estimate alone gives $25\cdot3^{m-2}$ before the diagonal correction. At $m=5$ that count is 675 and allows $N=31$. The new count is 1,200 and the target squared is 1,024.

No **linear** projection to additive site functions can retain separation. The mixed coefficient of $y_1 y_3$ points along $(0,0,1,\ldots,1)$, so every such projection kills that vector. Use $(x,y)=(1,0)$ everywhere except a zero at site four. Compare with the word zero everywhere except $(0,1)$ at site four. These have opposite verdicts and their outputs differ by precisely that vector. This family still has a direct nonlinear decoding argument. Its role is to distinguish the numerical certificates.

[checks.py](checks.py) enumerates all 59,049 five-site inputs and all 7,776 sign centres, finding 184 legal outputs. It also checks the five-value counterexample and all 81 linear perturbations of two independent ternary squares. Nine give four values, 36 give five and 36 give seven. These calculations are separate from the general Lean proofs.

## Reproduction

Run the independent finite checks here with `python3 -B checks.py`. From `lean/mettapedia` use

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py TopAudit TallyAudit
```

The [finite-field audit](../../TopAudit.lean) and [pair-count audit](../../TallyAudit.lean) name the results. The only local dependencies of the latter outside those two families are the derivative lemmas in [Cross](../../CrossAudit.lean). The executable statement of the unconditional strict bound is `Tally.ternary`. The rank and square estimate uses the original pair coordinates.
