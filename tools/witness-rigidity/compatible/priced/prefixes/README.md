# Ordered products from prefix ranks

For a fixed order, the exact width of a finite word observation $f:E^n\to K$ over a field is

$$
\max\left(1,\max_{0\le m\le n}\operatorname{rank}
     \big(f(uv)\big)_{u\in E^m,\ v\in E^{n-m}}\right).
$$

Assume a finite nonempty alphabet, $n>0$, and positive width. A program has a fixed input state and output state. Its value is that entry of the ordered product $M_1(x_1)\cdots M_n(x_n)$. There is one matrix per position and symbol, with no restriction on the field. The positive-width convention includes the zero table.

This is a formalization of the classical Nisan characterization. It also gives an exact width statement for limits of polynomial programs whose **output** specializes, with no prior bound on the degrees or the poles of the layers. The [network result](../networks) instead allows each layer to read both parties through an additive split. A prefix of the layer sequence and an arbitrary split of the inputs are different cuts.

## Why these ranks suffice

The forward direction is a matrix product. At the cut after $m$ symbols, the row vector computed from the left multiplies the column vector computed from the right. Their shared index is a program state.

For the converse, keep actual residual observations. A residual is the function of the unread suffix after some fixed prefix. The proof handles a **family** of such observations sharing one suffix program.

1. Form the matrix whose row is the pair of current observation and next symbol. The columns are all remaining suffixes.
2. Select a basis of actual rows, padded by repetitions up to the permitted width. Express every current row in that basis. Those coordinates give the next transition matrix for each symbol.
3. At every later cut the retained rows and their extensions are a sample of the original cut. No later rank increases. Repeat until a single symbol remains and write the answer into the requested column.

Here a representation can take arbitrary linear combinations of residual observations. An actual witness at a specified price requires a separate condition. For [traces permitting exact splicing](../networks#when-a-state-is-exactly-a-distinction) both costs agree. A shared linear span alone does not provide a witness selector.

## Polynomial coefficients and specialization

Use one letter from $\{0,\ldots,D\}$ for each exponent. Every program for this coefficient table yields the polynomial matrix layers

$$
L_i=\sum_{e=0}^D X_i^e M_i(e).
$$

The formal expansion is over a commutative ring and retains the matrix order. Equality to a target polynomial $f$ requires every nonzero monomial in $f$ to have each exponent at most $D$. This condition appears as `InBox`. Any finite layer degree is allowed in `AnyDegree`. On a target in the box, truncating larger layers and padding smaller ones preserve the same width.

For a commutative ring $R$, an injection $i:R\to L$ and a map $v:R\to K$ to fields, every matrix $A$ over $R$ satisfies

$$
\operatorname{rank} v(A) \le \operatorname{rank} i(A).
$$

Choose a nonvanishing minor of the specialized rank. Its determinant was already nonzero in the ring and stays nonzero under the injection. This argument puts no regularity condition on a factorization over $L$.

Consequently, if a polynomial over $R$ has a product of width $w$ over $L$, its specialization has a product of width $w$ over $K$. With a section on constants this is an exact equivalence between the existence of some such family and an ordinary width-$w$ product. In particular take $R=K[t]$, $L=K(t)$ and $v$ evaluation at zero. The layers can have poles in $t$, and only the complete output polynomial has to have coefficients in $K[t]$. `PolynomialBorder` specifies this algebraic model. For other choices of regular parameter ring the general theorem is `regular_iff`.

## Exact ranks for an elementary symmetric polynomial times a power sum

Let $f=e_k p_r$ in $n$ variables over a field, with $0\le k\le n$ and $r\ge1$. Here $p_r=\sum_i X_i^r$. For $n=1$ the width is one. For $n\ge2$ the following $W$ is the **minimum exact and border width in every variable order**.

| Case | $W$ |
|---|---|
| $r\ge2$ or $k=0$ | $2(1+\min(k,n-k))$ |
| $r=k=1$ | two in characteristic two, three otherwise |
| $r=1,\ k\ge2$ | $\min(2k,n,2(n-k+1))$ |

More precisely, the rank at any cut into $a,b>0$ variables is

$$
\min\left(W,\;2\min(a,b)+2-[r=1\ \land\ k\ge2]\right).
$$

A balanced cut attains $W$. Every order gives the same answer because the target polynomial is symmetric. These results concern ordered products of univariate matrix polynomials. Faster arithmetic circuits with other gates or other access to variables are outside the claim.

### Which exponent distinctions matter?

Each summand marks a subset of size $k$ and adds $r$ at one chosen position. Given the exponent and that position, subtracting $r$ recovers the subset. A nonzero coefficient requires total degree $k+r$. At this degree there are two possible shapes.

* A **plain** exponent has every coordinate zero or one. Its coefficient is $k+1$ when $r=1$ and zero otherwise.
* A **high** exponent has one coordinate greater than one, of value $r$ or $r+1$, and the rest at most one. That coordinate forces the choice of position, so its coefficient is one.

In a nonempty interval of length $a$ the possible plain degrees are $0$ through $a$. The high degrees are $\max(r,2)$ through $r+a$. At a cut, group the left words by their degree $t$ and shape and the right words by complementary degree $k+r-t$ and shape. At fixed $t$ the resulting block is

$$
\begin{pmatrix}
(k+1)[r=1] & 1\\
1 & 0
\end{pmatrix}
$$

with impossible rows and columns set to zero. This grouping preserves rank exactly. The general lemma `related_rank` only asks for relations on the two index sets that reach all nonzero rows and columns on both sides and preserve entries on related pairs. Both matrices have a common expansion on the related pairs.

Each surviving off-diagonal entry contributes one to rank. The top left entry contributes an additional dimension precisely when it is nonzero and both off-diagonal entries are absent. For this to happen, $r=1$ and both degrees must be at most one. This explains why the characteristic exception persists for all $n\ge2$ and only for $k=r=1$. The proof sums two interval lengths and the remaining contribution, including $k=0$.

The [formal result](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PowerElementaryExact.lean) starts at Mathlib's elementary symmetric polynomial and power sum. It includes the [OpenGoat question](https://opengoat.com/c/pnp/t/e1bde2c60d8461197fb0cf08d0c21672dedd8f79b00c8de1f76032e5831e9791) and the proper-cut calculation in arbitrary characteristic. The proof uses the classical coefficient dimension method cited below. Its extra calculation is the full piecewise rank profile and its dependence on the coefficient field.

## Integral representatives and rings with zero divisors

Let $R$ be a principal ideal domain with fraction field $K$. For every finite, nonempty alphabet, positive length, and $R$-valued table, its least width over $R$ equals its least width over $K$. This holds also for polynomial layers of arbitrary degree. The equality concerns the number of states. It gives no bound on the bit lengths of the entries.

At the first cut, form the module $H$ generated by the rows of $M$. A submodule of a finite free module over $R$ is finite free. Map its basis into the row space over $K$. Independence survives localization, so its size is at most the field rank. Pad with zeros if necessary. Writing $G$ for this table of generators, both changes of generators are integral.

$$
M=L G,\qquad G=C M.
$$

The first equality supplies the next transition. The second keeps **all** later cuts small. At each later prefix, a row of the new cut is a linear combination of old rows, restricted to common suffix columns. This replaces the field proof's sampling step. Sampling alone fails on the single-coordinate rows 2 and 3. Their module contains 1 but neither supplied row generates it.

There is a direct consequence for $e_k p_r$. A minimum-width program over the rationals descends to integer matrices, which map to every commutative ring. Over **every nontrivial commutative ring** the exact width for positive length is the same formula as above, with the characteristic test read as $2=0$ in the ring. In that case the smaller program comes from the field of two elements. A field quotient gives the lower bound except when it kills a nonzero two and $k=r=1$. At every proper cut the actual coefficient table has a minor $\operatorname{diag}(1,2,1)$. Padding any smaller factorization by zero columns would force its determinant to vanish. Thus even over $\mathbb Z/4$ this product requires width three.

The [general descent theorem](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IntegralWidthExact.lean) treats position-dependent products of a fixed length. For the related weighted automaton result with words of arbitrary length see [Buna-Marginean, Cheval, Shirmohammadi and Worrell, Theorem 4.2](https://arxiv.org/pdf/2310.14725#page=12). Their procedure deals with rational automata and recognizes integrality. Here integrality of the output is a hypothesis, and the proof is an existence theorem for a fixed order. The [ring calculation](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IntegralWidthRings.lean) uses residue fields and one determinant. The [universal upper bound](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IntegralWidthBound.lean) includes length zero, where the empty power sum is zero and two different states select a zero entry of the identity.

## When independent cut factorizations compose

The **inner rank** of a matrix $M$ is the least $w$ with $M=LG$ through $w$ coordinates. For every commutative Bézout ring, a finite table of positive word length has a width-$w$ product, $w>0$, **if and only if every prefix cut has inner rank at most $w$**. The cut factorizations need no compatibility data. This includes rings with zero divisors such as $\mathbb Z/m$.

There is a stronger condition on an individual matrix. Require

$$
M=L(CM)
$$

through $w$ coordinates. Then the shared states are linear combinations of the actual rows. Over a commutative Bézout ring this is equivalent to inner rank at most $w$. To see why, take any factorization $M=AB$ of the stated width. The first coordinates of the rows of $A$ generate a principal ideal. Choose a row combination whose first coordinate generates that ideal, subtract its multiples to clear the first coordinate, and recurse on the remaining coordinates. This gives at most $w$ generators in the row module of $A$. Multiplying them by $B$ gives the required rows of $CM$.

Conversely, if every finite single column has such a recovery at width one, every finitely generated ideal is principal. This gives a characterization of the **recovery property**. The assertion about joining cuts uses its sufficient direction. For a domain compare [Cohn, Free Ideal Rings and Localization in General Rings, Proposition 5.4.4](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/cohnfr.pdf#page=309). Here elimination uses only principality of finitely generated ideals and applies to the simultaneous ordered product.

At each step retain the recovered rows after one more letter. The new family at a later cut is a left multiple of a submatrix of the original family. Both operations preserve the upper bound on inner rank. Induction supplies one common suffix product. The proof extends verbatim to coefficient tables of bounded individual degree, with arbitrary finite degree allowed in a representation.

The [enumeration](bezout.py) compares independent cut factorizations against products directly for all three-bit width-one tables modulo 2 through 8. Modulo four, 1,486 tables pass the first cut and 1,486 pass the second. Exactly 460 pass both, the same set as the products. The matrix $2I_2$ over this ring has determinant zero and vanishes modulo two, yet direct enumeration gives inner rank two. Testing determinants alone would give a wrong answer.

The hypothesis matters. On $4h$ letters of a $q$-symbol alphabet, the [sharp counterexample](../coherence) attains width $q^h$ in one fixed integral domain despite inner rank one on every bipartition. The same table has width one in the ambient polynomial ring.

## Boundaries and prior work

* On the empty word, two is impossible over the rationals. A matrix product with no factors is the identity even though the one-entry cut has rank one.
* The zero observation passes every rank-zero test but has no program with a designated state at width zero.
* $X_0^{D+1}$ is nonzero and has a zero table at cutoff $D$. Testing only that table misses it.
* Specialization can strictly lower rank, already for the one-entry matrix $[t]$.
* Changing the input order can change width. The four-bit equality predicate $[a=c][b=d]$ has width four in order $a,b,c,d$ and two in order $a,c,b,d$ over the tested fields. Neither a fixed order nor an arbitrary collection of layer matrices ensures uniform construction of a family of circuits.

See [Forbes, Shpilka, Tzameret and Wigderson, Section 3.2](https://theoryofcomputing.org/articles/v017a010/v017a010.pdf#page=19) for the coefficient dimension method, and [the fixed-order characterization in the order-finding literature](https://drops.dagstuhl.de/storage/00lipics/lipics-vol360-fsttcs2025/html/LIPIcs.FSTTCS.2025.49/LIPIcs.FSTTCS.2025.49.html). [CslibFrontier's BorderROABP](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Arithmetic/BorderROABP.html) already documents exact reconstruction from Hankel rank and elimination of border approximations at the same width. This development gives a separate proof with actual-row sampling, general ring specializations and a finite word interface. It supplies the rank and specialization steps for the [OpenGoat symmetric polynomial question](https://opengoat.com/c/pnp/t/e1bde2c60d8461197fb0cf08d0c21672dedd8f79b00c8de1f76032e5831e9791). It gives no unrestricted circuit lower bound.

## Verification

| Modules in [WitnessRigidity](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) with prefix `PrefixRank` | Main results |
|---|---|
| Rows → Specialize | `factor`, `minor`, `specialize`, `polynomial` |
| Cuts → Lower | `cut_eq_split`, `split_le`, `Limit.bounded` |
| Advance → Exact → Border | `step`, `Shared.program`, `realizes_iff`, `border_iff` |
| Expansion → Polynomial | ordered expansion, `product_iff`, `nisan_split` |
| Degree → Regular → Controls | `any_iff`, `regular_iff`, `polynomialBorder_iff`, four boundary tests |

The `PowerElementary` dependency chain is Shape → Coeff → Degrees → Append, joined with Relation at Compression, then Two → Piece → Sum → Profile → Width → Exact. The [direct expansion](powers.py) checks 7,100 rank equalities over the rationals and prime fields of orders 2, 3, 5 and 7. It groups monomials by raw prefix and suffix, performs exact elimination and compares with both formulas on every cut for $1\le n\le8$, every $k$ and $1\le r\le5$.

The `IntegralWidth` chain is Basis → Advance → Exact → Bound → Minor → Square → Rings → Controls. The [integer check](integers.py) reconstructs all 6,561 tables with three binary inputs and outputs in $\{-1,0,1\}$, plus 126 four-bit tables. It checks both changes of generators at each stage and compares the widths with independent rational elimination. The final control counts the images of the square minor modulo 2 through 9.

The `BezoutWidth` chain is Rows → Factor → Cuts → Exact. See `bezout_iff` for the converse on single columns and `realizes` for the ordered product theorem.

Run from `lean/mettapedia` with the project dependencies.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.IntegralWidthControls Mettapedia.Combinatorics.WitnessRigidity.BezoutWidthExact
lake env python3 -B ../../tools/witness-rigidity/replay.py PrefixRankAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py PowerElementaryAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py IntegralWidthAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py BezoutWidthAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/prefixes/bezout.py
python3 -B ../../tools/witness-rigidity/compatible/priced/prefixes/integers.py
python3 -B ../../tools/witness-rigidity/compatible/priced/prefixes/powers.py
python3 -B ../../tools/witness-rigidity/compatible/priced/prefixes/check.py
```

[Independent controls](check.py) reconstruct each table with reduced bases, test every word, and compare the dimensions against a separate enumeration of determinants. Among all 256 Boolean tables on three bits, 28 have positive width one and 228 have width two in each of $\mathbb Q,\mathbb F_2,\mathbb F_3,\mathbb F_5$. Other controls cover changes of order and characteristic, a one-letter computation, and a rational factor with a pole whose product is regular.
