# How many values can a separating quadratic forget?

A quadratic map $P(c)=d+Lc+B(c,c)$ reads $m$ pairs of trits. It may mix sites freely. A word is legal when no letter is $(1,2)$ or $(2,1)$. Write $G$ for the legal words, $N=|P(G)|$. The only decoding requirement is $P(G)\cap P(G^c)=\varnothing$.

The [OpenGoat question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2) asks whether $N\ge 2^m$. The scalar mark $y^2-x^2$ in coordinates $x=a+b$, $y=a$ takes two legal values and a third on the forbidden letters. Use it independently at every site to attain equality.

Here are two ways to constrain a putative smaller example. One uses the derivative of the encoder. The other uses the degree of the decoder. Both allow redundant output coordinates. [Lean sources](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) and the [derivative](../../CrossAudit.lean) and [degree](../../SliceAudit.lean) audits give the exact hypotheses.

## What the derivative can hide

Call $c$ a sign centre if every $x_i$ is nonzero. Put $J=L+B(c,-)+B(-,c)$. Use two columns per site, applying $J$ to the centre letter there and to $(1,-1)$ there, with zeros elsewhere. Call these $A_i$ and $D_i$. For a kernel vector with radial coefficients $a$ and vertical coefficients $b$, reflection gives the same output at both endpoints. A site with both coefficients nonzero forbids exactly one endpoint. The sign of $a_i$ tells which one. Therefore such sites must occur on both sides or be absent.

The Jacobian argument in OpenGoat finding `409cac8ba66d` selects one independent column at each site. This gives rank at least $m$ and, for $m>0$, the unconditional bound $N^2>3^m$. We use its selection step. What happens when there is no rank to spare?

**At rank $m$ there is an exact matching law.** Every site has one zero column or belongs to a disjoint pair $i,j$ with

$$
A_i=A_j\ne0,\qquad D_j=tD_i\ne0,\quad t\in\{1,-1\}.
$$

Each pair contributes two independent directions. The different blocks are independent. This describes the kernel at a single centre, with a converse for the reflection test there. The underlying linear theorem `Cross.normal` works over every field of characteristic different from two, using the condition that each simultaneous nonzero coefficient pair must have a partner with opposite first coefficient.

To see the matching, select a basis with one column per site and express the other columns in it. Negating these coordinates gives a matrix $T$ for the kernel graph. A vector supported on one free coordinate forces the diagonal to vanish. Tests on two coordinates force an edge to run in both directions, with opposite choices of basis column. Its radial entry is $-1$. A fork would let the two leaves cancel the middle coordinate or produce a radial coefficient $-2$ there. In either case a three-coordinate test violates the partner condition. Conversely each allowed two-site block pairs every simultaneous nonzero pair with an opposite one. This proves the equivalence.

**If every sign centre has rank $m$ and no paired block, $N\ge2^m$.** The proof of `Cross.Ternary.sharp` needs only one zero column per site at every sign centre. The link between different centres matters here.

* Freeze the other letters. The nonconstant terms at one site are $ux+vy+Ax^2+Bxy+Cy^2$. Plug the six sign letters into the zero-column condition. When $C\ne0$, one obtains $u=v=0$. When $C=0$, a legal background forces $v\ne0$ by comparing the origin to a forbidden vertical letter. The six tests then give $(u,v)=\pm(A,B)$.
* Compare two sign backgrounds whose midpoint is legal. The signs in the second case must agree, since otherwise the vertical linear coefficient would vanish at the midpoint. Change a single outside site along either coordinate axis from $(1,0)$ in the new coordinates. Both tests have legal midpoints. The two linear coefficients are unchanged, so the symmetric cross terms vanish on all four pairs of coordinate axes at distinct sites.
* At the all-$(1,0)$ centre in these coordinates, choose independent derivative columns. Add either sign of each chosen input direction. All $2^m$ corners are legal. The quadratic part in these displacements is constant, and the linear part is injective. The more general `cube` requires vanishing only between the chosen directions.

Thus a smaller image would need a sign centre of excess rank or a paired block. The matching theorem alone does not exclude either. The additive-case result in finding `e32f0df2d04d` also applies once the mixed terms are gone. The new implication here goes from local derivative data to the disappearance of those terms. A single isolated rank test would miss this step.

## The degree paid for a change of input

Suppose the acceptance indicator factors through $P$ by a polynomial of degree $d$ on the outputs. Let $k$ suffice to interpolate every function on the legal colours by polynomials of degree at most $k$. Then

$$
d+k\ \ge\ 3m,\qquad
N^2>3^{3m-d}\quad\text{if }d<3m.
$$

The reusable lemma `Slice.transfer` works over arbitrary fields with specified families of scalar observations. Suppose each reading of $P$ has degree at most $e+t$, each reading changes by degree at most $e$ in passing to $Q$, and a mask $w$ has degree $r$. If interpolation on the $P$-values where the mask is nonzero costs $k$, then $w\,h(Q)$ has degree at most $r+de+kt$ for every degree-$d$ test $h$. Expand each product. With $a$ old readings and the rest differences, interpolate the old part on the mask support only if $a>k$. The old part costs at most $\min(a,k)(e+t)$.

Here shift every $x_i$ by one and mask by $\prod_i x_i$. Shift differences are affine. The masked acceptance test is a product of one-letter functions of degree four with nonzero top coefficient. Thus $4m\le m+d+k$. To bound interpolation, split the sample with a linear reading having $s$ nonempty levels. Correct the smallest level last at cost $s-1$, using $3^{s-1}\le s^2$. A missing point in the affine span rules out equality in the size estimate. Such a point exists for $m>0$ because the legal letters determine every quadratic, so even an illegal output lies in the affine span of the legal ones.

With $m$ output trits, lookup costs at most $2m$ and this recovers the strict half bound. The Jacobian argument already gives that numerical bound for **all** output dimensions. The degree estimate gives a separate constraint on which decoding tests can realize a given image size.

## Finite checks

[letters.py](letters.py) intersects all scalar quadratic partitions of nine letters. This enumerates vector outputs of arbitrary dimension up to their induced partition. Among 1,242 partitions, 250 separate, three use only two legal colours, and five satisfy the zero-column test at all six sign letters. For each separating partition one can double the weight of the two sign letters on a suitable line $y=jx$ to bring the sum of squared colour weights to at most 32 out of $8^2$. No single such choice works for all partitions. This is a one-letter experiment. It supplies no rule for combining the choices across mixed terms.

[pairs.cpp](pairs.cpp) exhausts **two sites with two output trits** after normalizing the derivative at the all-$(1,0)$ centre. Translate the output to zero there and change output basis. By the matching theorem there are three isolated patterns up to swapping sites, and one paired pattern up to negating the second vertical coordinate. The latter negation preserves the centre and legality. The program first filters the one-site restrictions and their union, then tests all $9^4$ mixed coefficient choices for each survivor.

| Selected pattern | Full coefficient choices tested | Separating | With mixed terms |
|---|---:|---:|---:|
| Radial, radial | 48,754,791 | 1 | 0 |
| Vertical, radial | 55,427,328 | 2 | 0 |
| Vertical, vertical | 67,119,030 | 4 | 0 |
| Paired | 35,836,182 | 0 | 0 |

All surviving normalized maps in this check are individual marks. The programs are independent finite checks, outside the Lean proofs. Run them in this directory.

```sh
python3 -B letters.py
g++ -std=c++17 -Wall -Wextra -pedantic -O3 pairs.cpp -o pairs
./pairs
```

For a clean Lean replay run from `lean/mettapedia`

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py CrossAudit SliceAudit
```
