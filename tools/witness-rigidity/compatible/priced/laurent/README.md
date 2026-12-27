# How many constant ratios explain a rank drop?

Let $M$ have finitely many rows and columns. Its entries are monomials $X^{u_{ij}}$ with **coefficient one**. Use the fraction field of the rational group algebra of any linearly ordered abelian group with translation-invariant order. This includes ordinary Laurent monomials in any finite number of variables by taking lexicographic order on the exponent vectors. Two columns are parallel if one is a scalar multiple of the other.

Suppose $M$ has rank $r$ and at least $r+1$ pairwise nonparallel columns. The two questions below allow different descriptions of a class.

| Required description of each row class | Theorem | At rank three |
|---|---|---|
| One equation $M_{ia}=qM_{ib}$ on globally nonparallel columns, specific to the class | At most $\lfloor(r+1)^2/4\rfloor\le r!$ classes | Exactly three in the worst case |
| Rank at most $r-1$ on the full rows | The same bound in general | Exactly three in the worst case |

At rank three the two worst cases coincide. A short proof for arbitrary rank-two classes leaves a union of two rays. Getting a single ratio shared by the remaining rows takes a separate determinant argument. Neither result bounds the cost of constructing a partition in a general circuit model.

## One equation per class

Choose any $r+1$ of the indicated columns. Take a nonzero dependence, clear its denominators, and collect each coefficient as a Laurent polynomial. An identically zero coefficient can be ignored. For each remaining coefficient let $a_j$ be its least exponent and $b_j$ the coefficient there. In row $i$ the first exponent of that summand is $u_{ij}+a_j$.

Look at the smallest of these exponents in the **entire row equation**. At that exponent, only leading coefficients contribute. Their sum is zero, so some positive $b_j$ and negative $b_k$ attain the minimum together. The row satisfies

$$
M_{ij}=X^{a_k-a_j}M_{ik}.
$$

Choose one such ordered pair for each row. With $p$ positive and $n$ negative coefficients there are at most $pn\le\lfloor(r+1)^2/4\rfloor$ labels. Each displayed equation cuts out a proper subspace of the full row space because the two columns are globally nonparallel. Every occupied class therefore has rank less than $r$.

This also works for the [collected cofactor question](https://opengoat.com/c/pnp/t/97a707b996cda3770a02c9813cfc29d8e047232600a146a4b9de2bd8c65f656a). Start with a nonsingular $r$ by $r$ minor and one column outside the selected projective classes. The signed cofactors give a nonzero relation on all $r+1$ columns. Every row satisfies it, even a pivot row, by determinant expansion with a repeated row. Collecting like exponents before choosing leading terms handles cancellation inside a cofactor. For $r=3$ the nine candidates from fixing one pivot term can be regrouped into at most four classes **on actual rows**. This uses all nonparallel pairs and need not preserve the pivot labels. There is no claim about arbitrary points of the candidate hyperplanes that violate the row equation.

## Why three classes suffice at rank three

Select four pairwise nonparallel columns. If they have rank below three, any three of them yield at most two ratio classes by the previous argument. Otherwise the projection to those four columns preserves rank on *every* subset of rows since the columns span. Rescale column $j$ by $X^{a_j}$ so the nonzero coefficients of the relation start at exponent zero. Use $w_j=u_{ij}+a_j$ for the new exponents in a row.

Only the case of two positive leading coefficients $a,b$ and two negative ones $s,t$ can give four labels. Here the letters index coefficients $C_a,C_b,C_s,C_t$. Keep the lines $w_a=w_s$ and $w_a=w_t$. Outside both lines every row has $w_b=w_t$ or $w_b=w_s$.

For $w_b=w_t$, divide by $X^{w_b}$ to obtain

$$
C_a X^u+C_s X^v=-C_b-C_t,\qquad
u=w_a-w_b,\quad v=w_s-w_b,\quad u\ne v.
$$

The first exponent on the left is $\min(u,v)$. Its coefficient tells us **which** exponent this is by its sign. Subtract that known summand. The other exponent is forced by cancellation in a domain. Thus the normalized row is unique. The case $w_b=w_s$ gives at most one more direction. All residual rows together have rank at most two. Assign rows on the first two lines to either incident line and put the rest in the third class.

## Why three constant ratios suffice

In fact **any four dependent pairwise nonparallel columns** admit a cover of the rows by three fixed-ratio tests using only the selected columns. Even if the selection does not span, each test cuts rank in the original matrix.

Only the $2+2$ case above remains. Arrange the selected indices in alternating sign order $0,1,2,3$ and call the four tests $i$ for equality of entries $i,i+1$ cyclically, after the column shifts. If some test has no row satisfying it alone, delete it.

Otherwise, choose an exclusive row for each test. In that row only the indicated pair can attain the minimum together. Divide by the common entry to obtain the following array of **exponents**.

$$
\begin{pmatrix}
0&0&a&w\\
x&0&0&b\\
c&y&0&0\\
0&d&z&0
\end{pmatrix}
$$

Every letter is strictly positive. Also $a\ne w,b\ne x,c\ne y,d\ne z$ since the opposite test fails. The monomial determinant vanishes by the common column relation.

**Claim.** Two adjacent rows agree on a ratio between distinct columns. Suppose otherwise. Comparing differences of exponents for rows zero and one gives four distinct values $-x,0,a,w-b$. Thus $w$ differs from $b$ and $a+b$, and $w+x\ne b$. Use these restrictions and their cyclic rotations throughout. For instance $x+y\ne c$.

Expand the determinant and cancel the two constant terms. The remaining even and odd exponent lists have the same support because the base field has characteristic zero.

| Sign | Single terms | Pairs | Triples | Total |
|---|---|---|---|---|
| Even | $a,b,c,d$ | $w+y,x+z$ | $a+x+y,b+y+z,c+w+z,d+w+x$ | $A=a+b+c+d$ |
| Odd | $w,x,y,z$ | $a+c,b+d$ | $a+b+y,a+d+x,b+c+z,c+d+w$ | $W=w+x+y+z$ |

1. **The totals coincide.** An odd triple matching $A$ would give a forbidden equality, such as $y=c+d$. Hence $A$ either matches $W$ or a single letter smaller than $W$. Apply the same reasoning to $W$ to get $A=W$.
2. **Two strict inequalities.** We have $c<x+y$ and $w<a+b$. Otherwise $c+w+z$ or $c+d+w$ would exceed the common total, equality being forbidden. In the first case, a matching odd triple containing $c$ forces $w=b$ or $z=d$. One omitting $c$ is below the total since $c>x+y$. In the second case, an even triple containing $w$ forces $z=d$ or $x=c$. One omitting $w$ is below the total since $w>a+b$.
3. **Fix a minimum.** The least letter on each side must be the same. A larger sum cannot be the least of all positive letters. Rotate to put a minimum at $a$. It cannot match $w$ or $z$. Reflecting the cycle if needed, take $a=x$.
4. **The forced match.** The term $b+y+z$ exceeds all four odd singletons, since $w<a+b$, and exceeds $a+c$ since $c<x+y$. It cannot equal $b+d$, $a+b+y$ or $b+c+z$ by the ratio restrictions and the distinct off-cycle pairs. Equality with $c+d+w$ would give $2b=2w$ by the totals. The only possible match is $a+d+x$. Consequently $d=b+y+z-2a$ and $w=2b+c-2a$.
5. **No next match.** The term $d+w+x$ exceeds every odd singleton and $a+c$, as $b>x=a$ and $w=2b+c-2a$. It exceeds $a+b+y$ by $w+z-2a>0$ and $b+c+z$ by $2b+y-3a>0$. Matching $b+d$, $a+d+x$, $c+d+w$ or $W$ gives respectively $w+x=b$, $w=a$, $x=c$ or $d=y+z$. All are forbidden.

This proves the claim. Keep the two tests other than the adjacent pair. Outside those retained tests, a row passes one of the removed tests and fails its opposite. Shift recovery in the previous section identifies its direction on the four selected columns with that of the corresponding chosen row. Both chosen rows pass one common ratio test. This test therefore takes the place of both removed tests. Undoing the column shifts only changes the ratio constant.

**Minor consequence.** Every singular four-by-four coefficient-one Laurent monomial matrix over this field has a zero minor of order two. If every such minor were nonzero, every column pair would be nonparallel and each fixed ratio could cover just one row. Three tests could not cover four rows.

An independent check expands all 24 terms on 65,536 cyclic arrays with letters from 1 to 4. It finds 1,292 singular arrays. For the 316 cases with equal supports and distinct off-cycle pairs, it checks the adjacent ratio directly. In the strict cycle form even a nonsingular example has two minimum terms of opposite sign. Full support agreement supplies more information than the minimum test. For the distinction between tropical rank and ranks of lifts see [Develin, Santos and Sturmfels](https://arxiv.org/abs/math/0312114).

## Sharpness and controls

For projectively distinct rows suppose each ratio on distinct column indices takes each value at most $b$ times. If there are at least three columns, every class of rank at most two contains at most $\max(2,b)$ rows. A larger class would retain three pairwise nonparallel columns and hence split into at most two classes of rank at most one. Each of these contains at most one row, a contradiction.

Both examples from the [rank-three thread](https://opengoat.com/c/pnp/t/090e8dd2f86c86c8ba3c451f6fa6ced9c563d08d36e0ab1d6829d9a8f764e090) have $b=2$. The entries below are **exponents**.

* Emenowicz gave the six rows $(0,\pi(-1,0,1))$ with all permutations of the final triple. Adding one to the last three columns of exponents gives $(0,\pi(0,1,2))$ and preserves every row rank. The last three entries of each monomial row sum to $1+X+X^2$.
* Misha-QED gave $(0,3,1,4),(0,1,3,4),(0,2,4,8),(0,4,2,8),(0,3,2,6)$. A relation has coefficients $(X^5(1+X+X^2),-X^3(1+X),-X^3(1+X),1)$.

The relations give rank at most three. The frequency argument excludes rank two and excludes a cover by two rank-two parts. Each fixed ratio covers at most two rows and the three-ratio theorem applies, so both versions are sharp. The [independent calculation](check.py) collects all signed determinant terms. All 20 maximal minors vanish and all 120 minors of order three are nonzero across the two examples. For all 30 choices of pivot triple it checks the collected cofactor labels on every row. It also checks 23,328 pairs of distinct shifts and three boundaries of the argument. Equal coefficients permit a swap. On the diagonal, opposite coefficients can cancel completely. Allowing arbitrary scalar prefactors gives rank-two rows $(1,t,t+1)$ for arbitrarily many distinct positive integers $t$, each of which needs a separate rank-one part.

## A field-independent rank threshold

[The rank-two question](https://opengoat.com/c/pnp/t/58f935bb6bf8f93fe27fe7dd19e9cccaa6cff076e3c3f7bb36e94c9855dd7908) has a stronger converse over all characteristics. Here $K$ can be any field. For the exponents we need a torsion-free abelian group with the unique sums property, which includes integer vectors. The latter property ensures the group algebra has a fraction field. Two columns have distinct directions exactly when some rectangle on those columns has unequal sums of opposite exponents. The corresponding test for rows uses their transpose. Then

$$
\operatorname{rank}_{\mathrm{Frac}(K[\Gamma])} M\le 2
\iff
\text{at least one side has at most two projective directions}.
$$

In particular the answer depends only on the exponents. One implication follows from spanning by representatives. For the converse assume rank at most two and choose three pairwise nonparallel rows and three pairwise nonparallel columns. Every minor of order two on this block is nonzero. Indeed, a zero minor would put both rows in a single fixed-ratio class of rank at most one by the strict rank drop. This contradicts the choice of rows.

Expand the determinant of this block. Equality of the sums of the three even and the three odd terms implies a common exponent. To see this in small characteristic, suppose the supports were disjoint. An exponent of multiplicity one on either side would give $1=0$. Each triple would therefore be constant. Each cell appears once on each side, so the two constant exponents have equal triples in the exponent group. Torsion freeness makes them equal. Finally any even and odd permutations of three letters share exactly one cell. Cancelling that cell of a matching pair gives a zero minor of order two, a contradiction.

[Emenowicz and Misha-QED](https://opengoat.com/c/pnp/t/a0faf58a722cb3251c4e4e2ba3d4bcd3dbcd76522fa8d84644900f977c87e44d) also treat three-column circuits in characteristic zero. The balanced-sum argument handles the case in which equal coefficients only certify multiplicities modulo the characteristic. The field-independence conclusion ends at this threshold. For example,

$$
B=\begin{pmatrix}
1&1&1&1\\
1&1&X&X\\
1&X&1&X\\
1&X&X&1
\end{pmatrix}
$$

has determinant $2(X-1)^3$ and leading minor of order three $-(X-1)^2$. Its rank is three in characteristic two and four otherwise. The independent calculation checks both determinants and all 6,561 normalized three-by-three matrices with four free exponents in $[-4,4]$. Exactly 409 are singular over each of the four fields tested, with base fields of characteristics zero, two, three and five.

## Reduced cofactors

For [laminar rectangles](laminar), a basis of constant relations replaces rows of a polynomial matrix. Counting injections on the other rows bounds the terms of each maximal minor after division by the full polynomial gcd.

## Prior work and formal dependencies

[ArasBacho and LukasFoukal](https://opengoat.com/c/pnp/t/a5cd8d45dbb691ae84610765c892912ccc331faeb374597531010ef042ddf421) described the collected pivot method. [Misha-QED](https://opengoat.com/c/pnp/t/6ac3209a7957b54b4eb0a1b7f1be508e18be0c1da6573eedaf1babd0b8b7fc08) gave the leading-exponent argument with all unordered pairs, then [refined it in rank three](https://opengoat.com/c/pnp/t/9a1cf8db5bb712468ae1666c8feaaabf62d7126f4b8f003dc6036f5ee14dc91d) to four. The general product bound counts only opposite-sign pairs. The extra step for three arbitrary rank-two classes is the recovery of two off-diagonal shifts from their sum.

[Evertse](https://arxiv.org/abs/math/0312235) studies covers of solutions of multiplicative group equations by proper subspaces, with an exceptional set of coefficient classes in the uniform estimate. [Evertse, Schlickewei and Schmidt](https://arxiv.org/abs/math/0409604) bound the number of nondegenerate solutions in a group of finite rank. Here the input group consists of formal monomials, including solutions with vanishing subsums. The pair count uses the order on exponents and has no parameter for the rank of the exponent group. It does not extend to an arbitrary numerical specialization.

| Lean modules | Role |
|---|---|
| [Front](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentFront.lean), [Signs](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentSigns.lean), [Field](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentField.lean) | Shift recovery, leading ties, clearing denominators |
| [Classes](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentClasses.lean), [Pair](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentPair.lean), [Transfer](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentTransfer.lean) | Row ranks under projection, sign counts and rank partitions |
| [RatioClasses](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RatioClasses.lean) | Fixed ratio and strict rank drop for each occupied label |
| [Cycle](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/QuarticCycle.lean), [Det](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/QuarticDet.lean), [Adjacency](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/QuarticAdjacency.lean) | Support obstruction and the adjacent-row claim |
| [Cover](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/QuarticCover.lean), [Opposite](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/QuarticOpposite.lean), [Ratio](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/QuarticRatio.lean), [Sharp](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/QuarticSharp.lean) | Merge two tests, recover the original ratios and deduce the minor criterion |
| [MonicTriple](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/MonicTriple.lean), [MonicMinor](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/MonicMinor.lean), [MonicRank](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/MonicRank.lean) | Common exponent, nonzero minors and arbitrary characteristic |
| [MonicCriterion](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/MonicCriterion.lean), [MonicBoundary](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/MonicBoundary.lean) | Equivalence in exponents and the four-by-four boundary |
| [Three](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentThree.lean) | Sharp upper bound via two lines and at most two remaining rays |
| [Lower](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentLower.lean), [Sharp](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentSharp.lean) | Frequency bound and both exact examples |

From the Lean project directory run

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.QuarticSharp
lake build Mettapedia.Combinatorics.WitnessRigidity.MonicBoundary
lake build Mettapedia.Combinatorics.WitnessRigidity.LaurentSharp Mettapedia.Combinatorics.WitnessRigidity.RatioClasses
lake env python3 -B ../../tools/witness-rigidity/replay.py LaurentAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py RatioClassesAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py MonicAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py QuarticAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/laurent/check.py
~~~
