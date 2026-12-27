# When does the factorial bound become an equality?

The [bound](..) for laminar variable rectangles counts injections from $r-a$ retained rows into $r$ columns. In a full spark $r$ by $r+1$ matrix over the rationals, can one maximal minor really have $r!/a!$ monomials after division by the common polynomial gcd? The [OpenGoat follow-up](https://opengoat.com/c/pnp/t/70940259e3aca8575688cd47077d961744b0c6a343e7a9a40d5307714cdc54d0) asks for the pairs $(r,a)$, where $a$ is the dimension of the constant row space over the base field. The written answer is finding 3446321.

Let $m(d)$ be the largest size of a set of vertices of the Boolean $d$-cube such that every $d+1$ of them are affinely independent over the rationals.

| Parameters | Equality attainable |
|---|---|
| $a=0$ or $a=1$, with $a\le r$ | Always |
| $2\le a<r$ | Exactly when $r\le m(a-1)$ |
| $a=r\ge2$ | Exactly when $r\ge3$ |

This is a finite decision criterion even without a formula for $m$. For the middle row, prepend a row of ones to every binary $(a-1)$ by $r$ array. For each array take the product of the squares of all $a$ by $a$ minors. The sum of the products is positive exactly in the attainable cases.

**Proof status.** Lean proves both directions of the table, including the construction. [SharpCofactors.rational](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SharpCofactorsPairs.lean) works for any prescribed deletion. Its [hypothesis](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SharpCofactorsPrimitive.lean) records the common polynomial gcd, the primitive quotients before and after signing and the dimension of their signed relations. The theorem `disjoint` in the same family converts any successful finite laminar family to a disjoint realization. The small maxima are separate exact computations. The asymptotic existence statement uses an external random matrix theorem.

## Arbitrary fields and more columns

Here is a second proof that works in every characteristic. Fix a field $K$, $0\le a\le r<n$ and a prescribed $r$-set $J$ of columns. Require that every maximal minor is nonzero. The [exact criterion](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SharpPairsEquivalence.lean) for factorial equality on $J$ is the existence of an $a$ by $n$ binary matrix $B$ with the following properties.

* There is a row of ones if $a>0$.
* Every $a$-set of columns in $J$ is a basis.
* Every $r$-set of columns contains a basis.

The [basis count](../bases) forces every $a$-set in $J$ to be a basis. For necessity of ones, suppose $a>0$ and ones is absent from the constant subspace $V$. Then $a<r$ and the [exchange argument](../bases/exchange) forces $V$ to vanish on $J$ outside each basis. For every position of $J$ there is a basis missing it. Thus $V$ vanishes on all of $J$, a contradiction. [Extending ones](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SharpPairsRoot.lean) to a binary basis for $V$ gives the array. Every other $r$-set must contain a basis by the same count and nonvanishing. Conversely the generic completion in the construction below attains the basis count on every set. This works even if $a=0$, when the empty set is a basis.

When $n+a\le 2r$, [every two selections](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SharpPairsOverlap.lean) of $r$ columns intersect in at least $a$ positions. Hence for $a>0$ one may simply repeat an existing column outside the target until the width is $n$. At $a=r>0$ every $r$ columns of the entire array must be independent.

For $n=r+1$ and characteristic different from two the opening table holds with affine independence taken over $K$. In characteristic two, the [complete list](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BooleanEndpointPairs.lean) for this width is

$$
a=0,\qquad a=1\le r,\qquad\text{or}\qquad
a\ge3\text{ odd and }r\in\{a,a+1\}.
$$

To see the obstruction, take any $a+1$ columns of a binary array in which every $a$ columns are independent. In characteristic two all signed deletion minors are one. Indeed [squaring](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BooleanEndpointBinary.lean) fixes the entries and hence the minors. A nonzero field element equal to its square is one. The cofactor identity gives a zero sum of the selected columns, so the ones row forces $a$ odd. Two different selections with $a$ common columns would force their two remaining columns to coincide. This is impossible for $a\ge2$.

The width obstruction also follows from [Tutte's binary matroid characterization, Theorem 2.1 here](https://www.math.lsu.edu/~oxley/BinOrTernV5.pdf#page=4). The uniform matroid of rank $a\ge2$ on $a+2$ points has a $U_{2,4}$ minor. The parity condition uses the additional ones row. [Alexeev, Cahill and Mixon](https://borisalexeev.com/pdf/spark.pdf#page=16) prove density of full spark frames in the continuous setting. Here both the Boolean restriction and the passage back to laminar polynomial matrices matter.

## Why a second spare column always fails in characteristic two

[ArrayWidth.classification](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayWidthClassification.lean) completes the list at **every** $n>r$ in characteristic two. The cases $a=0$ and $a=1\le r$ work at every width. For $a\ge2$ the only possibilities are

$$
n=r+1,\qquad a\ge3\text{ odd},\qquad r\in\{a,a+1\}.
$$

The previous obstruction settles $a=r$. If $a<r$, applying the same obstruction just to the target gives $r=a+1$ and $a$ odd. Here only the target has to be in general position. The other selections need only span. This weaker requirement needs a separate argument.

1. Choose $a$ target columns as a basis and [normalize](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayWidthNormalize.lean) them to the identity. All coordinates remain binary since squaring fixes both sides of the basis equations. The remaining target column is ones by the zero sum. Every column has coordinate sum one since the original array had a row of ones.
2. Adjoin a zero row for comparison. Index the rows by the target columns, with zero corresponding to the ones column. Any two rows agree on all target columns except their two labels.
3. Suppose there are two extra columns. Their [pairs of entries](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayWidthTwo.lean) must distinguish every pair of rows. Otherwise remove the two target labels and insert the extras. The resulting $r$ columns have two equal rows or a zero row in the normalized array, so they cannot span.
4. There are at least four rows including zero. The only possible injection into the four binary pairs uses all four. But then the first extra column [sums to zero](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayWidthFour.lean). This contradicts step 1.

[An independent enumeration](extensions.py) chooses an unordered target of distinct cube vertices, then an unordered pair of extra vertices with repetitions allowed. It checks every $r$-set containing both extras directly. For $a=5,r=6,n=8$ the counts are as follows.

| Field | Passing targets | Extensions tested | Extensions passing |
|---|---:|---:|---:|
| $\mathbb Q$ | 1088 | 147968 | 9600 |
| $\mathbb F_2$ | 448 | 60928 | 0 |
| $\mathbb F_3$ | 912 | 124032 | 6720 |
| $\mathbb F_5$ | 1088 | 147968 | 9600 |

For example, write each number on four bits and prepend a one. Over the rationals, the target $0,1,2,4,9,14$ admits extras $7,10$. The enumeration also verifies this example by direct matrix ranks.

## An independent necessity argument in characteristic zero

In fact the [necessary condition](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisjointCosetsNecessary.lean) works in arbitrary codimension over any field of characteristic zero. Only one nonzero maximal minor is required. Fix a target column list $J$ at equality. Write $b=r-a$, assume $a>0$, and work in the independent increment coordinates of the [primitive presentation](..).

* Let $V$ consist of constant rows in the fraction-field row space. Define $U$ to contain the constant output directions $u$ for which $Ay=d u$ for some polynomial vector $y$ and nonzero polynomial $d$, with $vy=0$ for every $v\in V$. These vectors form a subspace. Replacing $a$ original rows by a basis of $V$ while preserving rank shows that the remaining $b$ row positions detect $U$. Any output vanishing on those positions is zero.
* Each rectangle contributes an increment times $u_i v_i^T$, with both vectors binary. Either $v_i\in V$ or $u_i\in U$. Indeed, if $v_i$ is outside, take a kernel vector seen by $v_i$. Negate the corresponding increment in that vector. The result still reads zero on $V$, while its image under the original matrix is a nonzero polynomial multiple of $u_i$. Negating **all** increments does the same for the constant all-ones term. In particular either the column ones vector is in $V$ or the row ones vector is in $U$.
* These alternatives yield a [binary generating set](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReachableRowsBinary.lean) for $V$. Expand any constant relation as a polynomial combination of rows after clearing a denominator. The combination annihilates all reachable directions by definition. Thus only terms with column indicators in $V$ are needed. Extracting a nonzero coefficient of the denominator descends the expression to the ground field.
* Equality forces every injection to have a distinct exponent and a completing permutation without a zero factor. Every nonzero vector in $V$ can serve as one of the replacement rows. If it is supported on at most $b$ target columns, an injection can occupy all of them. Thus every $a$ target positions detect $V$. Each retained row has pairwise distinct entries on $J$, since a repeated entry would let a free row exchange columns with a constant row without changing the exponent.

The key extra restriction is that **ones belongs to $V$**. Assume the contrary. Then $U$ contains ones, so every original row can be retained in some maximal presentation by [row exchange](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TightWeightsExchange.lean). Thus all rows separate the paths through the target columns.

Choose a minimal nonempty rectangle $R\times T$ with row indicator outside $U$. Such a rectangle exists by the generating argument and $a>0$. Its column indicator belongs to $V$, so $k=|J\cap T|\ge b+1$. For each of these $k$ columns remove from $R$ all rows covered there by strict subrectangles. The remaining sets $S_j$ have indicators congruent to $\mathbf{1}_R$ modulo $U$. This follows by taking the union of a laminar family of subsets with indicators in $U$. Each $S_j$ is nonempty. They are pairwise disjoint, since two surviving cells in the same row would have the same ancestor rectangles.

The following [diagonal argument](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisjointCosetsDiagonal.lean) is independent of the matrix problem. The $k$ vectors

$$
w_j=\mathbf{1}+\sum_\ell(\mathbf{1}_{S_j}-\mathbf{1}_{S_\ell})
$$

belong to $U$. On a point of $S_i$, the vector $w_j$ takes the value $k$ for $j=i$ and zero otherwise. They are independent, contradicting detection by $b$ coordinates. The assumption $k\ne0$ in the field matters. In characteristic two the two singleton indicators in two coordinates lie in one nonzero coset modulo the span of ones.

Extend ones to a binary basis for $V$ and restrict to the target columns. Every maximal minor survives, giving the required affine general position. If $a=r$ and every original maximal minor is nonzero, the basis has to work on **all** columns by [proportionality](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisjointCosetsFull.lean). Three points cannot fit this condition on a one-dimensional Boolean cube, ruling out $a=r=2$.

## Construction

For $1\le a<r$ take a passing array with the leading ones row and duplicate one column. For $a=1$ the array is just ones. Use these $a$ binary rows as constants and fill $b$ additional rows with independent variables, one per cell. For $a=0$ start directly with the variable rows. Every column deletion leaves constant rank $a$. Expanding on the variable rows gives at least one nonzero term per deletion. For the deletion of the duplicate every injection contributes, with coefficient the corresponding signed minor of the constant basis. Different injections give distinct terms. The minors are primitive because omitting a variable's column gives a nonzero determinant independent of it. A constant row outside the binary span would give a nonzero bordered minor by the same expansion, so the dimension is exactly $a$.

Realize each binary row except the first by putting a fresh variable on its support and ones elsewhere. Subtracting the first row and dividing by the variable minus one recovers the binary row. All determinants acquire the same factor. All nonempty variable rectangles are disjoint.

For $a=r\ge3$ use ones and the indicators of pairs $\{i,r\}$ for $1\le i<r$ on $r+1$ columns. The kernel consists of multiples of $(1,\ldots,1,-1,2-r)$, with every coordinate nonzero. Use the same realization. When $a=r=1$ the ones row alone suffices.

For general $K$ take $a=r=m+2\ge3$. Designate two central columns, $m$ leaves and one isolated column. Use the row of ones, the indicator of the central pair and one indicator for each leaf paired with either central column. A kernel vector takes opposite values $x,-x$ at the central columns, and the negative of its neighbour's value at each leaf. Its remaining coordinate is minus the sum of the leaf values. All maximal minors survive when the imbalance of leaf counts is nonzero in $K$, by the [kernel test](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BooleanEndpointImbalance.lean). Placing every leaf on one side and moving just one leaf give imbalances $m$ and $m-2$. [One works](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BooleanEndpointEndpoint.lean) whenever $2\ne0$ or $r$ is odd.

## How large is the cube configuration?

Two parallel coordinate slices each contain at most $d$ points, so $m(d)\le 2d$. If equality holds then each bit is balanced, and each pair of bits agrees on exactly half the points by slicing with the two hyperplanes $x_i=x_j$ and $x_i+x_j=1$. The sum of pairwise Hamming distances of three binary rows is even. Applying this to two bit rows and the all-ones row gives $3d$ even when $d\ge2$. Lean proves the [strict bound for odd dimensions at least three](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisjointCosetsParity.lean).

A lower bound follows from [Tikhomirov's singularity theorem](https://arxiv.org/abs/1812.09016). Fix $c>1$ with $c^c/(c-1)^{c-1}<2$, for example $1.293$. For $a$ sufficiently large, $m(a-1)\ge\lfloor ca\rfloor$. Take a random $a$ by $\lfloor ca\rfloor$ matrix of independent uniform signs. Each $a$-column minor is singular with probability $(1/2+o(1))^a$. Stirling's formula and the union bound make the probability that any such minor is singular tend to zero. Multiply each column by its first entry, then replace each later row by half its sum with the first. The resulting array has the required binary form. This argument gives no effective small threshold.

## Exact finite controls

| Cube dimension $d$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| Maximum $m(d)$ | 2 | 4 | 5 | 6 | 7 | 9 | 10 | 12 |
| Sets of size $d+1$ | 1 | 4 | 58 | 3008 | 556192 | | | |
| Sets of size $d+2$ | 0 | 1 | 8 | 1088 | 309056 | | | |

[The vertex enumeration](cube.py) translates a point to zero by complementing coordinates. It checks all simplices through zero by integer Laplace expansion, then extends each sorted set one vertex at a time. Double counting pairs of a set and a marked vertex converts the counts through zero to counts of all subsets. This enumerates dimensions one through five. It also checks the larger positive witnesses independently with SymPy, including all 220 minors at $d=8$.

[The row enumeration](slices.cpp) checks the maxima through dimension eight. Its first three output columns are $a$, the tested width, and one for existence or zero for impossibility. They are followed by visit counts by depth and the witness rows as integer bit masks. The leading ones row is implicit. The width-12 example at $a=9$ is supplied directly and verified. Each negative search is exhaustive, and deleting columns preserves the property.

* In sign coordinates each row can be complemented and any row can become the all-ones row by multiplying columns by signs. In bit coordinates this last operation is XOR with the chosen pivot, including the formerly constant row in the new list. All these operations preserve every independence test. Orient each bit row to have at most half the bits set.
* Among all equivalent arrays take a lexicographically greatest tuple of row masks. The masks strictly decrease. Columns read from high to low are lexicographically decreasing, with ties allowed on a prefix. A prefix cannot be improved by changing its pivot, reordering its rows, flipping their orientations and sorting columns. Any such improvement extends to the rest of the matrix by using the same pivot and column permutation and orienting the remaining rows afresh. The search tries every possible next mask consistent with these facts.
* Row weights and pairwise distances obey both slice bounds. The rows already present must be independent on every $a$-column set. This check uses fraction-free elimination after subtracting one column and expanding along the ones row. Exact divisions are checked. The entries at each stage are signed subdeterminants of matrices of order at most nine with entries of magnitude at most one. Hadamard's inequality bounds them by $9^{9/2}$, so signed 64-bit arithmetic suffices even before cancellation.
* At $a=8$ and width 11 the extra pivot and ordering tests cut the number of six-bit-row prefixes inspected after rank filtering from 150213 to 434. Both runs were negative. These are counts of surviving prefixes.

[The field checks](../fields.py) enumerate all subsets of size $d+2$ of the Boolean cube, directly testing determinants. They also check 638 maximal minors of the two-centre constructions through height 12 and compute polynomial gcds and coefficient ranks for ten examples. At height five, the one-sided tree fails in characteristic three. Moving a single leaf gives primitive minors of size one. Duplicating the isolated column and adding a free row then gives support sizes $6,2,2,2,2,2,6$.

| $d$ | $\mathbb Q$ | $\mathbb F_2$ | $\mathbb F_3$ | $\mathbb F_5$ |
|---|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 | 0 |
| 2 | 1 | 1 | 1 | 1 |
| 3 | 8 | 0 | 8 | 8 |
| 4 | 1088 | 448 | 912 | 1088 |

## Verification

Run the following from this directory. The positive controls use Python with SymPy and the second enumeration uses C++20.

```sh
python3 -B cube.py
python3 -B ../fields.py
python3 -B extensions.py
g++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic slices.cpp -o slices
./slices
```

Run the Lean audits from `lean/mettapedia`. The [injection](../../../../../TightWeightsAudit.lean), [reachability](../../../../../ReachableRowsAudit.lean) and [coset](../../../../../DisjointCosetsAudit.lean) audits cover 19, 23 and 36 results. The [rectangular equality](../../../../../SharpPairsAudit.lean), [endpoint](../../../../../BooleanEndpointAudit.lean) and [primitive cofactor](../../../../../SharpCofactorsAudit.lean) audits cover 16, 17 and 10 further results. The [width audit](../../../../../ArrayWidthAudit.lean) adds 18.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayWidthClassification
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayWidthAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py SharpPairsAudit BooleanEndpointAudit SharpCofactorsAudit
for family in TightWeights ReachableRows DisjointCosets
do
  lake env python3 -B ../../tools/witness-rigidity/replay.py "$family"Audit
done
```

The result controls the size of an expanded witness in a specified representation. It gives no lower bound for a computation that shares subexpressions or chooses a different presentation.
