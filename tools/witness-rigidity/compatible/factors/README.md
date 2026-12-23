# What can still be read from a sum?

A sensor produces a value in an abelian group $G$. On positive inputs its values form $A$, on negative inputs $B$, and $A\cap B=\varnothing$. Another independent sensor adds an unknown value from $C$. Its contribution is compatible when
$$
(A+C)\cap(B+C)=\varnothing.
$$
This permits every $C$ which leaves the original verdict readable. For a conjunction of verdicts we can take $C$ to be the second sensor's positive values. Separating the conjunction entails this compatibility.

**Which readings $r$ of the first sensor on positive inputs can still be recovered from the sum, for every compatible $C$?** The decoder may depend on $C$. The reading must be the same across contexts.

For $a,b\in A$ say the pair is protected if
$$
a-b\in (A-B)\cup(B-A).
$$
Here subtraction denotes the set of pairwise differences. There are three equivalent tests.

1. For every compatible $C$, there is a function $d_C$ with $d_C(a+c)=r(a)$ for all $a\in A$, $c\in C$.
2. Every pair in $A$ distinguished by $r$ is protected.
3. Draw an edge for each unprotected pair in $A$. The reading factors uniquely through the quotient by connected components, with isolated points outside $A$.

The proof of 1 and 2 works one pair at a time. If $a+c=b+d$ with $c,d\in C$ and $a-b=x-y$ for $x\in A$, $y\in B$, then $x+c=y+d$, which violates compatibility. The other sign exchanges $c,d$. Conversely, if the pair lacks protection, **$C=\{a,b\}$ itself is compatible** and the two orders give the same sum. For 3, equality of a reading propagates along paths, even when different edges require different contexts. See [the two-point test](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SumFactorLaw.lean) and [the universal property and decoder](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SumFactorQuotient.lean).

## Counting and composing

Call a pair of populations covered if all distinct positive pairs are protected. For any compatible $C$ the addition map on $A\times C$ is then injective. For finite sets this gives
$$
|A+C|=|A|\,|C|.
$$

The [composition law](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SumFactorComposition.lean) holds in arbitrary abelian groups. If $(A,B)$ and $(C,D)$ are covered, so is $(A+C,E)$ whenever $E$ contains $(B+C)\cup(A+D)$. In a difference of two distinct sums, choose a component with distinct values. Use its witness of opposite verdicts and keep both values of the other component positive, reversing their order when needed. Coverage also passes through additive maps. Disjointness must be checked separately after each operation.

There is a useful lower bound even without coverage. Take $T\subseteq A$ with all its distinct pairs protected, allowing witnesses from all of $A$. For finite sets the same injection gives
$$
|A+C|\ge |T|\,|C|.
$$
Choosing one point per value of a recoverable reading gives $|r(A)|\,|C|$. The [packing bound](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SumFactorPacking.lean) can be strictly stronger than this reading bound.

## Why maximal extensions enter

Over $\mathbb F_3$, fix any safe subspace $K$ disjoint from $A-B$. Let $\pi$ be the quotient by $K$. A reading $r$ on the quotient survives all compatible additive contexts for $(\pi A,\pi B)$ **if and only if** for every maximal safe subspace $M$ containing $K$,
$$
a,b\in A,\quad a-b\in M \quad\Longrightarrow\quad r(\pi a)=r(\pi b).
$$

Indeed $K+\langle a-b\rangle$ fails safety exactly when the quotient pair is protected. The only possible nonzero coefficients are $1,-1$. If adding this line is safe, some maximal extension contains it by the [completion theorem](../README.md). Thus in the ternary setting every maximal safe quotient is covered. See [the extension criterion](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SumFactorExtension.lean).

This gives an operational meaning to the actual maximal extensions in the Bennett and Goertzel motivation. Their membership relations tell us which readings can survive arbitrary compatible sums. Counting the extensions would drop this information. The statement concerns the specified addition law and verdict. It makes no complexity separation claim.

The field matters. In $\mathbb F_5$ take $A=\{0,1\}$, $B=\{3\}$, $K=0$. There is no larger safe subspace, yet the compatible $C=\{0,1\}$ loses the distinction between 0 and 1.

## Two sensors with identical population sizes

In $\mathbb F_3^2$ take $B=\{0\}$ and four positive values.

* One representative from each line through zero protects every nonzero difference. The sum has size $4|C|$ for every compatible $C$.
* Take instead both signs of each coordinate vector. Cross-axis pairs are unprotected, forming a connected four-cycle. Every universally readable function is constant on the positives. Still, the two opposite points on one axis form a protected subset, giving a factor of two. This is sharp with $C$ the diagonal line, since the four points occupy exactly the two other cosets.

On two independent copies with separate coordinates, the first sensor retains 16 positive distinctions. The second retains one, since a two-value context in either coordinate still connects the four-cycle there with the other coordinate fixed. On the second example the packing bound gives four by taking the product of the two opposite-point subsets. A product of the diagonal contexts attains it.

[The finite check](checks.py) compares direct collisions, the two-point criterion and all maximal safe subspaces for all $3^9=19{,}683$ disjoint ordered pairs of populations on the plane. There are 825,864 compatible triples $(A,B,C)$, including empty sets, and 13,067 fully recoverable pairs $(A,B)$. Run `python3 -B checks.py` here. The [Lean audit](../../SumFactorAudit.lean) covers the general results. Use `python3 -B ../kernels/export.py factors` to obtain the proofs with Mathlib imports alone.
