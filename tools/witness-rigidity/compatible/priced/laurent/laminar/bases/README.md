# The exact contribution of a column basis

Fix a field $K$ and an $r$ by $n$ matrix $A$ of the [laminar rectangle form](..). Each entry is the squarefree product of the variables whose rectangles contain it. Assume some maximal minor is nonzero. Let $V$ be the constant rows in the row span over the fraction field, $a=\dim_K V$ and $b=r-a$. For a set $J$ of $r$ columns write $N_V(J)$ for the number of $a$-subsets $X\subseteq J$ on which the coordinate projection of $V$ is injective. Equivalently, take any basis matrix for $V$ and count its nonzero maximal minors on $J$. This is a count of **bases of the column matroid contained in** $J$.

The [upper bound](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GenericCompletionBound.lean) for the corresponding maximal minor $P_J$ and the polynomial gcd $g$ of all the maximal minors is

$$
|\operatorname{supp}(P_J/g)| \le b!\,N_V(J).
$$

It works over every field. It recovers $r!/a!$ by bounding $N_V(J)$ by $\binom ra$. Zero bases on $J$ force $P_J=0$.

**Simultaneous attainment.** Let $n>r$ and prescribe $V\subseteq K^n$ of dimension at most $r$. Suppose it is spanned by binary rows, and either contains the ones vector or is the zero space. Then one matrix of *disjoint* variable rectangles realizes $V$ and attains the bound on **every** $J$, including those with zero count. See [BinaryRealization.realize](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryRealizationEnvelope.lean). The binary generation hypothesis is automatic if $V$ arises from a laminar matrix. The mathematical questions motivating the result concern [arbitrary codimension](https://opengoat.com/c/pnp/t/fa772fc2357ec0c3fa56c6bb75b3ef0e916db863b3b445f5a8493f2275815d71) and [equality in the factorial bound](https://opengoat.com/c/pnp/t/70940259e3aca8575688cd47077d961744b0c6a343e7a9a40d5307714cdc54d0).

The [complete classification](exchange) adds a converse and a further construction. When $V$ is nonzero and omits ones, simultaneous attainment is possible exactly for coordinate spaces with $a<r$. It follows that every optimal laminar board has a disjoint realization with the same constant row space.

For example, take $a=2$, $r=3$ and two blocks of three columns. Let $V$ be the vectors constant on each block. Of twenty triples, the two monochromatic triples give zero. Each other triple has two ways to select representatives of the blocks. The exact simultaneous maximum is therefore eighteen binomials and two zeros. The factorial bound would allow three terms in each of the twenty minors.

## Counting without assuming that signs agree

In the [generic completion](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GenericCompletionFormula.lean) keep a basis for $V$ and add $b$ rows of independent variables, one for each cell. A determinant term chooses an injection of the free rows into $J$. To read its coefficient, set the selected cells to one and the other free cells to zero. Every other injection has a zero factor. The selected matrix is nonsingular precisely when its unused columns form a basis, since a kernel vector vanishes on the selected positions. Each basis gives $b!$ bijections of free rows with the complement. This proves the formula over any field even if the matrix has zero, repeated or dependent columns in the fixed rows.

For the upper bound apply [constant-row replacement](..) in the increment coordinates. It provides fixed rows spanning $V$ and retained rows which become monomials in the original coordinates. The resulting determinant has the support size of the reduced minor. It is a monomial specialization of the generic completion. Every monomial goes to at most one monomial, so collisions and cancellations can only reduce the count.

## Removing the last potential common factor

Let $T$ be the generic completion. It has a nonzero maximal minor by extending a column basis to $r$ columns. A constant row $v$ in its row space cannot replace a free row while maintaining full rank. Otherwise the updated matrix would have the same row space and would be independent of that row's variables. Its polynomial cofactor tests on the omitted row would then hold for every specialization. Choose a nonzero minor of the updated matrix and specialize the omitted row to the coordinate vector of a column outside the minor. The test on these $r+1$ columns would read the nonzero determinant as zero.

Thus the fixed rows already span all constants. Suppressing any one free variable changes its row along one constant direction. The [primitive presentation theorem](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WideMinorsPrimitive.lean) applies to $T$ itself. This proves that its entire family of maximal minors is primitive, even when **every** nonzero minor uses a specified column.

To obtain a monomial matrix, include the ones vector in the binary basis whenever the space is nonzero. Give each fixed row $D_i$ a private variable $z_i$ on its zeros, leaving ones elsewhere. The new row is $z_i\mathbf 1+(1-z_i)D_i$. Setting $z_i=0$ recovers the generic completion. Subtracting $z_i$ times the ones row recovers $(1-z_i)D_i$ without division. Hence the row spaces agree, and the primitive minors of $T$ give exactly the reduced support sizes for the board. All variable rectangles are pairwise disjoint.

## A derivative argument valid in characteristic two

In increment coordinates let $A$ be the sum of the all-ones matrix and independent variables times binary rank-one matrices. Let $U$ consist of constant output vectors obtainable up to a nonzero polynomial factor by applying $A$ to a vector annihilated by $V$. If a derivation $\partial$ satisfies

$$
\partial A=B+uv^T,\qquad \operatorname{row}(B)\subseteq\operatorname{row}(A)
$$

for constant $u,v$, then $v\in V$ or $u\in U$. If $v$ is outside, take a polynomial kernel vector $y$ with $v^Ty\ne0$. All constant rows still annihilate $\partial y$. Differentiating gives $A\partial y=-u(v^Ty)$. The [formal argument](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/KernelDerivativeDirection.lean) constructs such a vector from a single failed cofactor test.

Partial derivatives isolate the variable rectangles. The negative Euler derivation takes $A$ to $-A+\mathbf 1\mathbf 1^T$, isolating the root. This step avoids division by two. A polynomial combination of rows equal to a nonzero polynomial times a constant vector must annihilate all reachable output directions. Thus the remaining binary column indicators generate $V$ after extracting a nonzero coefficient. See [KernelDerivative.generators](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/KernelDerivativeRectangles.lean).

## Scope and comparison

[Denham, Schulze and Walther, Definition 3.2 and Lemma 3.23](https://arxiv.org/pdf/1902.06507#page=23) give a configuration polynomial with a monomial per basis and squared determinant weights. Here the generic completion distinguishes the $b!$ assignments over each complementary set. Laplace expansion supplies the familiar basis count. The further assertions concern its survival after a common polynomial gcd, the simultaneous optimum with prescribed constant rows, and realization within the laminar class. A bound on expanded terms does not bound circuit size with shared intermediate results.

## Verification

Run the [independent controls](../test_profile.py) with SymPy from the repository root. They compute determinants and their polynomial gcd, recover $V$ from the coefficient equations on all bordered minors, then count bases by ranks on complementary columns. The examples include mandatory columns, strict inequality when entries coincide, and a space without ones. One example has 18 bases over the rationals, 12 in characteristic two and 17 in characteristic three. The three Lean audits cover [44 generic completion results](../../../../../GenericCompletionAudit.lean), [22 realization results](../../../../../BinaryRealizationAudit.lean) and [12 derivative results](../../../../../KernelDerivativeAudit.lean).

```sh
python3 -B tools/witness-rigidity/compatible/priced/laurent/laminar/test_profile.py
cd lean/mettapedia
lake build Mettapedia.Combinatorics.WitnessRigidity.BinaryRealizationEnvelope
for family in GenericCompletion BinaryRealization KernelDerivative
do
  lake env python3 -B ../../tools/witness-rigidity/replay.py "$family"Audit
done
```
