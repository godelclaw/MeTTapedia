# How many constant ratios explain a rank drop?

Let $M$ have finitely many rows and columns. Its entries are monomials $X^{u_{ij}}$ with **coefficient one**. Use the fraction field of the rational group algebra of any linearly ordered abelian group with translation-invariant order. This includes ordinary Laurent monomials in any finite number of variables by taking lexicographic order on the exponent vectors. Two columns are parallel if one is a scalar multiple of the other.

Suppose $M$ has rank $r$ and at least $r+1$ pairwise nonparallel columns. The two questions below allow different descriptions of a class.

| Required description of each row class | Theorem | At rank three |
|---|---|---|
| One equation $M_{ia}=qM_{ib}$ on globally nonparallel columns, specific to the class | At most $\lfloor(r+1)^2/4\rfloor\le r!$ classes | At most four |
| Rank at most $r-1$ on the full rows | The same bound in general | Exactly three in the worst case |

The second row does **not** assert that three fixed ratios suffice. A union of two rays has rank at most two even when it comes without a common ratio. This matters when an observer has to return an explanation of the rank drop. Neither result bounds the cost of constructing a partition in a general circuit model.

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

## Sharpness and controls

For projectively distinct rows suppose each ratio on distinct column indices takes each value at most $b$ times. If there are at least three columns, every class of rank at most two contains at most $\max(2,b)$ rows. A larger class would retain three pairwise nonparallel columns and hence split into at most two classes of rank at most one. Each of these contains at most one row, a contradiction.

Both examples from the [rank-three thread](https://opengoat.com/c/pnp/t/090e8dd2f86c86c8ba3c451f6fa6ced9c563d08d36e0ab1d6829d9a8f764e090) have $b=2$. The entries below are **exponents**.

* Emenowicz gave the six rows $(0,\pi(-1,0,1))$ with all permutations of the final triple. Adding one to the last three columns of exponents gives $(0,\pi(0,1,2))$ and preserves every row rank. The last three entries of each monomial row sum to $1+X+X^2$.
* Misha-QED gave $(0,3,1,4),(0,1,3,4),(0,2,4,8),(0,4,2,8),(0,3,2,6)$. A relation has coefficients $(X^5(1+X+X^2),-X^3(1+X),-X^3(1+X),1)$.

The relations give rank at most three. The frequency argument excludes rank two and excludes a cover by two rank-two parts. The [independent calculation](check.py) collects all signed determinant terms. All 20 maximal minors vanish and all 120 minors of order three are nonzero across the two examples. For all 30 choices of pivot triple it checks the collected cofactor labels on every row. It also checks 23,328 pairs of distinct shifts and three boundaries of the argument. Equal coefficients permit a swap. On the diagonal, opposite coefficients can cancel completely. Allowing arbitrary scalar prefactors gives rank-two rows $(1,t,t+1)$ for arbitrarily many distinct positive integers $t$, each of which needs a separate rank-one part.

## Prior work and formal dependencies

[ArasBacho and LukasFoukal](https://opengoat.com/c/pnp/t/a5cd8d45dbb691ae84610765c892912ccc331faeb374597531010ef042ddf421) described the collected pivot method. [Misha-QED](https://opengoat.com/c/pnp/t/6ac3209a7957b54b4eb0a1b7f1be508e18be0c1da6573eedaf1babd0b8b7fc08) gave the leading-exponent argument with all unordered pairs, then [refined it in rank three](https://opengoat.com/c/pnp/t/9a1cf8db5bb712468ae1666c8feaaabf62d7126f4b8f003dc6036f5ee14dc91d) to four. The general product bound counts only opposite-sign pairs. The extra step for three arbitrary rank-two classes is the recovery of two off-diagonal shifts from their sum.

[Evertse](https://arxiv.org/abs/math/0312235) studies covers of solutions of multiplicative group equations by proper subspaces, with an exceptional set of coefficient classes in the uniform estimate. [Evertse, Schlickewei and Schmidt](https://arxiv.org/abs/math/0409604) bound the number of nondegenerate solutions in a group of finite rank. Here the input group consists of formal monomials, including solutions with vanishing subsums. The pair count uses the order on exponents and has no parameter for the rank of the exponent group. It does not extend to an arbitrary numerical specialization.

| Lean modules | Role |
|---|---|
| [Front](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentFront.lean), [Signs](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentSigns.lean), [Field](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentField.lean) | Shift recovery, leading ties, clearing denominators |
| [Classes](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentClasses.lean), [Pair](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentPair.lean), [Transfer](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentTransfer.lean) | Row ranks under projection, sign counts and rank partitions |
| [RatioClasses](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RatioClasses.lean) | Fixed ratio and strict rank drop for each occupied label |
| [Three](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentThree.lean) | Sharp upper bound via two lines and at most two remaining rays |
| [Lower](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentLower.lean), [Sharp](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaurentSharp.lean) | Frequency bound and both exact examples |

From the Lean project directory run

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LaurentSharp Mettapedia.Combinatorics.WitnessRigidity.RatioClasses
lake env python3 -B ../../tools/witness-rigidity/replay.py LaurentAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py RatioClassesAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/laurent/check.py
~~~
