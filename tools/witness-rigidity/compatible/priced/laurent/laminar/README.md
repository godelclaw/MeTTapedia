# How many terms can survive division by the gcd?

Let $A$ be an $r$ by $r+1$ matrix over a polynomial ring over a field. Each variable marks a rectangle of cells. Rectangles can coincide, contain one another or be disjoint. The entry at a cell is the product of the variables marking it, with empty product one. Assume **one maximal minor is nonzero**.

Write $P$ for the signed maximal minors and $H=P/\gcd(P)$ for their primitive vector. Let $a$ be the dimension over the ground field of the constant rows $v$ satisfying $vH=0$. Then

$$
a!\,|\operatorname{supp} H_j| \le r!
$$

for every deletion $j$. Changing the signs of coordinates leaves both counts unchanged. The result holds in arbitrary characteristic. The same relation space is obtained from $P$ before division.

The [OpenGoat question](https://opengoat.com/c/pnp/t/5b0f24d2128b019f8f92f72463cfc4ccc0ea28f8de447c1485ab4b5500c4f8c1) asks for $r!$ with all maximal minors nonzero over the rationals. The written proof uses the thread's tree coordinates and differentiates a kernel vector. Finding 3443822 received a positive mathematical reply in event 3445281. The proof here uses specialization and row exchange. Its central theorem, [LaminarMinors.improved](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaminarMinorsFactorial.lean), takes the universal property of a polynomial gcd as input. The companion theorem `reduced_exists` supplies one.

The [column matroid bound](bases) refines the factorial to $(r-a)!$ times the number of column bases contained in the selected minor. When the constant space contains ones, a single disjoint realization attains these bounds simultaneously in positive codimension.

The [equality criterion](equality) relates sharpness to affine general position on a Boolean cube. The connection comes from asking which row directions remain observable after replacement.

## Why division matters

Before division the determinant expansion gives $r!$ summands. After division there is no such automatic bound. For example, $(x^{17}-1)/(x-1)$ has seventeen terms. See also [Example 1 in the paper on sparse factorization](https://drops.dagstuhl.de/storage/00lipics/lipics-vol040-approx-random2015/LIPIcs.APPROX-RANDOM.2015.943/LIPIcs.APPROX-RANDOM.2015.943.pdf#page=2) for the multivariate blow-up. Here each variable's effect can be confined to a constant row direction.

1. **Coordinates.** Chain ties between equal rectangles. Set $d_i=(x_i-1)\prod_{k\text{ above }i}x_k$. The sum $1+\sum d_i$ over a cell's path telescopes to its entry. In the $d$ variables, setting $d_i$ to zero changes each row by a multiple of the same constant row, the column indicator of rectangle $i$. Symbolic matrix theory also exploits the ranks of coefficient matrices, for example in [Hirai and Iwamasa](https://arxiv.org/abs/2004.10443). Here the object to control is the common divisor of an entire family of determinants.
2. **Replacement.** Among full matrices $B$ obtained by replacing rows by constant relations on $P$ in the new coordinates, maximize the number of replacements. These rows are independent, and they span every constant relation. Indeed a further constant relation can be expanded in the rows of $B$ by Cramer's rule. A nonzero coefficient at an unreplaced row allows another replacement. Once only the constant rows occur, extracting a nonzero coefficient of the common denominator gives a dependence over the ground field. Thus exactly $a$ rows were replaced.
3. **Primitivity.** Suppose a variable occurs in a common divisor of the minors of $B$. Append its constant direction as a row. The enlarged determinant is divisible by the same divisor and independent of that variable by row addition. It must vanish. Hence the direction is a constant relation. Its coefficients at unreplaced rows vanish, so adding multiples of it to those rows leaves all minors unchanged. They too are independent of the variable, contradicting one nonzero minor. This argument needs only the row change law and works even when the changes are nonlinear.
4. **Transfer.** The cofactor vectors are proportional by the row equations. The maximal replacement gives a primitive representative in the new variables. In the original variables it can acquire only a monomial common factor. Each $x_i$ is the image of the sum for its path divided by the sum for its strict ancestors, with a one included in both sums. The denominator maps to a monomial. Clear denominators simultaneously for a proposed common factor and all its quotients. Primitivity in the source forces the factor to divide a product of the clearing monomials. Multiplying by one monomial translates the support.
5. **Count.** Keep only the injection from the $r-a$ unreplaced rows to columns of the minor. All permutations with the same injection have the same exponent. This leaves $r!/a!$ possibilities, with further cancellations allowed.

The first step uses both geometric hypotheses. The third step would fail for a variable moving two independent directions. For rows $(x,0,1)$ and $(0,x,y)$ the minors have gcd $x$ and there are no constant relations. The fourth step matters even for laminar examples. The rows $(x,x,1)$ and $(xy,xz,w)$ have gcd $x$ too, despite the lack of constant relations. A common monomial can be acquired on changing variables.

## Arbitrarily many columns

For an $r$ by $n$ matrix of full row rank, take $a$ to be the dimension over the ground field of the constant rows in its row space over the fraction field. Divide every maximal minor by the gcd of **all** maximal minors. The same $r!/a!$ bound holds for each quotient. This gives an all-field form of [the rectangular follow-up](https://opengoat.com/c/pnp/t/fa772fc2357ec0c3fa56c6bb75b3ef0e916db863b3b445f5a8493f2275815d71), answered over the rationals in OpenGoat finding 3445930. The written argument differentiates a kernel basis. The [Lean statement](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WideMinorsStandard.lean) uses ordinary matrix rank, the row span in the fraction field and a gcd taken over any collection covering the maximal column sets.

The change in codimension matters. Take rows $(x,x,x,1)$ and $(y_1,y_2,y_3,y_4)$. On the first three columns there is a constant all-ones row in the span and a common factor $x$. On all four, the constant space is zero and the gcd is one. Proving bounds for individual subarrays with their own divisors does not address the global quotient.

The proof uses a single replacement matrix for all columns. A vector $v$ passes a test on $r+1$ columns if the corresponding bordered determinant vanishes. Take a nonzero pivot minor $\Delta$ on a column list $c$. On each extra column the test gives the same expansion

$$
\Delta v=\sum_i \det\big((A[i\leftarrow v])_c\big)\, A_i.
$$

This proves membership in the fraction-field span. Conversely any such membership forces every test to vanish. Applying the formula to each replacement row gives a single transition matrix and proportionality of **all** maximal minors, including the zero ones. In step 3 above the variable's direction must pass every test, so saturation again forces primitivity. No assumption on which minor survives the projection is needed.

## Dependency map

| Lean family | Main conclusion | Dependencies |
|---|---|---|
| [PrimitiveRows.presentation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimitiveRowsPresentation.lean) | A constant basis and primitive minors in one matrix | Cofactor identities, specialization, maximal replacement, coefficient extraction |
| [MonomialChart.support_bound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/MonomialChartBound.lean) | Denominator clearing preserves term counts up to translation, then injections bound the counts | PrimitiveRows and a monomial denominator for each target variable |
| [LaminarMinors.improved](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LaminarMinorsFactorial.lean) | The exact factorial inequality for each reduced deletion | MonomialChart and the chain of sets through each cell |
| [WideMinors.member_field](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WideMinorsSpace.lean) | Cofactor tests are equivalent to membership over a fraction field | Cramer's rule on one pivot |
| [WideMinors.presentation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WideMinorsTransfer.lean) | One primitive presentation for every column list | Global saturation and proportionality |
| [WideMinors.standard](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WideMinorsStandard.lean) | A bound for any reduced minor of a rectangular matrix | [Rank](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WideMinorsRank.lean), [column sets](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WideMinorsLists.lean) and monomial change of coordinates |

This gives a bound on explicit polynomial witnesses in a specified representation. A circuit can share intermediate products, and the number of terms gives no general lower bound on the cost of computing the polynomial. No P versus NP conclusion follows.

## Verification

Run the following from the repository root. The [independent check](check.py) uses SymPy (tested with 1.9) to compute determinants, polynomial gcds and coefficient ranks directly. Two constant blocks remove the common binomial $ad-bc$ over the rationals and in characteristics two and five. The five support sizes are $6,6,8,8,8$. The four corners of a square with one repeated column and one generic row give $4,2,2,2,4$ at $r=4,a=3$. For a three-by-six matrix with two blocks of three columns the reduced family has two zero minors and eighteen binomials in all three fields. The rectangular controls compute the dimension from the coefficient equations on every set of $r+1$ columns. The checks also include coincident roots, a zero minor, the two-direction failure and generic equality.

```sh
python3 -B tools/witness-rigidity/compatible/priced/laurent/laminar/check.py
cd lean/mettapedia
lake build Mettapedia.Combinatorics.WitnessRigidity.LaminarMinorsFactorial \
  Mettapedia.Combinatorics.WitnessRigidity.WideMinorsStandard
for family in PrimitiveRows MonomialChart LaminarMinors WideMinors
do
  lake env python3 -B ../../tools/witness-rigidity/replay.py "$family"Audit
done
```

The [primitive](../../../../PrimitiveRowsAudit.lean), [change of coordinates](../../../../MonomialChartAudit.lean) and [laminar](../../../../LaminarMinorsAudit.lean) checks list 49, 23 and 28 results respectively. The [rectangular audit](../../../../WideMinorsAudit.lean) adds 44.
