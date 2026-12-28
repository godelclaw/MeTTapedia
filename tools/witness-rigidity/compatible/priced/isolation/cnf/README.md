# Which witnesses can a CNF filter observe?

A column is a subset of the full Boolean cube. Its index succeeds on a formula if it contains exactly one model. Say that two CNFs are close at distance $c$ when at most $c$ clauses of each are absent from the other. We count distinct clauses and allow arbitrary width. Changing a single sign in a clause gives distance at most one.

## One list for every close pair

Consider any family of at most $2^b$ descriptions over $n$ Boolean variables. Define

$$
L=(2n+1)^{2c}(n+2)\,8(b+4nc+1).
$$

* There is a fixed list of $L$ affine columns with a common successful index for every close pair that shares a model.
* There is a fixed list of $L^2$ columns, each a union of two affine columns, with a common successful index for every close pair of satisfiable formulas. The selected models can be different.

Both lists cover every satisfiable description by the diagonal case. Empty affine fibers and repeated entries are allowed. The bounds are polynomial in $n,b$ for constant $c$. The list precedes the choice of a particular reduction within this family.

Consequently, a reduction that represents two opposite inputs by a close satisfiable pair cannot force **every** successful index in the second list to decode the target bit. This holds even if the decoder has unlimited computation on the index. It also holds with a visible summary that is equal on the two inputs when the list is used in that summary cell. An algorithm could still choose among successes in a way that conveys the answer. The argument gives no upper bound for computing such a choice.

### Proof

Write the two formulas as $A=C\land A_0$ and $B=C\land B_0$ using the common clauses $C$. At any model of $A$ pick one true literal per clause of $A_0$. Their conjunction defines a cylinder $U$ on at most $c$ coordinates. Every model of $B$ in $U$ is a model of $A$. The symmetric construction gives $V$.

For a common model, make both choices there. Inside $U\cap V$ the model sets agree and are nonempty. For disjoint model sets, take the two choices independently. Now $B$ has no model in $U$, and $A$ has none in $V$. The cylinders themselves can overlap outside $C$.

There are at most $(2n+1)^c$ padded literal lists. Precompile ordinary affine isolators simultaneously for every description restricted by every ordered pair of cylinders. The family of restricted descriptions has size at most $2^{b+4nc}$. The [finite isolation bound](../README.md) supplies $(n+2)8(b+4nc+1)$ columns. Intersect each with each pair of cylinders. These are still affine. In the disjoint case, use $U,U$ and $V,V$ separately and take a union of the two resulting columns. Include all ordered unions, with repetitions to cover the common case.

The local condition in `Protected` needs only a family of gates. A gate at a model of $A$ must contain that model and make the second relation a subrelation of the first. The proof of `pair_protected` is independent of clause syntax. Affine closure and the finite list bound enter at the precompilation step.

### Why the second affine piece matters

Take a visible prefix bit $p$ and $r$ tail bits. Common clauses say that $p=1$ forces the tail to equal $d$. Set $p$ to opposite values with unit clauses. At $p=0$ every tail works. At $p=1$ only $d$ works. An affine column isolating at $p=0$ contains at most one point at $p=1$, since the two nonempty fibers of a linear system are translates. Thus at least $2^r$ affine columns are needed to give a common successful index for every $d$. Matching columns fixing one tail attain this. The single union $\{p=1\}\cup\{(0,0^r)\}$ handles every $d$.

### Sources and checks

[IsolationEquations](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationEquations.lean) treats linear equations and intersections.
[IsolationWindow](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationWindow.lean) proves the clause certificate.
[IsolationPaired](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationPaired.lean) proves the abstract pair theorem.
[IsolationPerturb](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationPerturb.lean) proves the cardinalities and both simultaneous results, including the decoding obstruction.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.IsolationPerturb
lake env python3 -B ../../tools/witness-rigidity/replay.py IsolationPerturbAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/cylinders.py
~~~

Run from the Lean project. The control enumerates all common truth sets on one to three bits and all pairs of single additional clauses up to tautology, including an empty clause and an absent clause. It checks 172,965 pairs with a common model and 7,220 disjoint satisfiable pairs. It also enumerates affine fibers for the two-prefix example up to three tail bits.

The counting input is the classical Valiant–Vazirani method. [Dell et al.](https://pages.cs.wisc.edu/~dieter/Papers/isolation-full.pdf) study the success probability and complexity of producing isolating reductions. [Cslib's Lean development](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Complexity/Classes/ValiantVazirani/Reduction.html) proves a probability bound and unique extension in a CNF encoding. Here the additional requirement is simultaneous reuse of the **same index** on two nearby descriptions. The proofs use the local finite counting lemmas in this repository.

## A state lower bound with every auxiliary bit visible

The close-pair obstruction permits a successful transfer across a **gap**. Use the [bipartite graphs and partition theorem](../gap/README.md) with $n$ vertices, at most $100n$ directed edges and constants $D$ and $E=8D^2+10000$. Each arc carries a label of $r=2E$ bits. Set $m=200r$ and use a word of length $m$ at each vertex to observe all incident label bits with constant padding.

Before any designated labeling is chosen, build equality tests for **all** local words at every vertex. Force one variable $\top$ to true. For every pattern $p$ use a fresh true initial variable and one auxiliary variable per nonempty prefix. The next prefix equals the conjunction of the preceding prefix and the appropriate signed input bit. Encode this equivalence by three clauses, repeating a literal to fill short clauses. Every raw labeling has exactly one extension, determined solely by that labeling.

Fix a filter list with at most $2^n$ columns. A filter may observe the entire extension or, in the projected version, the raw labels. More generally one may observe any fixed map injective on the codes. In each case there is a labeling $d$ for which the following family forces at least $2^{\lfloor n/D\rfloor}$ states with at most $\lfloor n/10000\rfloor$ rereads. For vertex $i$, let $P_i$ be the variable matching the local word of $d$. Append the single clause

$$
(\ell_i \lor P_i \lor P_i),\qquad
\ell_i = \begin{cases}
\top & x_i=1,\\
\neg\top & x_i=0.
\end{cases}
$$

The full extension of $d$ satisfies every instance. Its other models correspond exactly to arbitrary changes of the labels on arcs with both endpoints selected. Each $x_i$ controls one physical sign bit. The header for a variable is any fixed injective bit string. Every physical position can be read in any order and a reread is each query beyond the first at its address. The state bound applies even to a selector specialized to $d$, the list and the encoding. The budget uses the vertex count as its denominator.

The decisive condition is that the **code** of any labeling precedes $d$. The final clauses select tests by name. A circuit built just for $d$ could instead expose whether all labels equal $d$. In that case the one filter demanding that bit isolates the designated labeling on every input. Merely requiring a unique extension does not prevent this failure.

### Formalization and controls

[TripleGrid](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TripleGrid.lean) gives the physical encoding and its wiring.
[TripleWord](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TripleWord.lean) and [TripleTests](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TripleTests.lean) prove the gate semantics and unique extension.
[TripleSlots](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TripleSlots.lean) and [TripleEdges](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TripleEdges.lean) supply the local observations and identify the partition.
[TripleSelector](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TripleSelector.lean) proves the bound for any graph satisfying the gap theorem, any choice of adequate slots and each choice of observation. Different lists and observations can require different $d$.

Run from the Lean project.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TripleSelector
lake env python3 -B ../../tools/witness-rigidity/replay.py TripleSelectorAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/cnf/triples.py
~~~

The independent control checks 295,312 full assignments for small pattern gates, including padding and repeated inputs. A second test serializes and parses every instance for a path of three vertices with two directed copies per edge. It checks all 2,048 triples of designated labeling, input and candidate labeling, as well as 3,856 single-bit corruptions of the fixed truth value or auxiliary gates. These are semantic checks at small sizes. They do not measure asymptotic state complexity.

## Quasilinear length and universal validity

For polynomial list sizes we can substantially shrink the alphabet. [TripleLarge.all_large](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TripleLarge.lean) gives constants $D>0$ and $c$ independent of the polynomial degree $d$. For every fixed $d$ and every sufficiently large even $n$ there are dimensions $W,C\le cn$ with the following properties. Use $W$ named variables and $C$ ordered clauses of three literal slots each, allowing repetitions. Each name takes $\lceil\log_2 W\rceil$ bits followed or preceded by a separate sign. The address space has size

$$
B=3C(1+\lceil\log_2 W\rceil)
\le 3cn(1+\lceil\log_2 c\rceil+\lceil\log_2 n\rceil).
$$

For either observation convention there is a fixed list of at most $B^2$ affine columns covering every satisfiable grid of these dimensions. In the projected convention an observation is counted once even when many extensions exist. For **every** fixed list of at most $B^d$ columns, any deterministic branching program selecting a successful index on every satisfiable grid within $\lfloor n/10000\rfloor$ rereads has at least $2^{\lfloor n/D\rfloor}$ states. The list is unrestricted and may depend on the name code. Unsatisfiable grids impose no condition. For lists failing coverage there is no such program. Taking $d\ge 2$ includes the exhibited valid lists.

### Counting the smallest free sets

Let $M$ be the number of directed arcs and put $t=\lfloor n/E\rfloor+1$. If a column isolates a labeling when a set of at least $t$ coordinates is free, it also isolates it when only a chosen $t$ of those coordinates are free. Each fixed set of $t$ free coordinates has $q^{M-t}$ classes when $t\le M$. Counting the columns and these sets gives a sufficient condition for the decoder,

$$
K\binom{M}{t}<q^t .
$$

When $t>M$ there is no forbidden input. Otherwise $M\le100n<100Et$ gives $\binom{M}{t}\le (400E)^t$ by weighting subsets of cardinality at most $t$ by $(200E)^{-|S|}$. Hence $K\le2^{t-1}$ suffices with

$$
r=\lceil\log_2(800E)\rceil,\qquad q=2^r,\qquad m=200r.
$$

This proves an exponential list allowance with a smaller exponent than the first construction. With $2^m\le(1600E)^{200}$ local patterns, the exact counts are

$$
W=1+Mr+n2^m(m+1),\qquad C=1+n+n2^m(1+3m).
$$

One can take $c=2+100r+2^m(1+3m)$. This constant is still enormous. The size estimate concerns growth in $n$. An elementary power bound absorbs $B^d$ into $2^{\lfloor n/E\rfloor}$ eventually. Finally, the injection of grids into $B$ bits permits simultaneous affine isolation on all grids by the [finite list theorem](../README.md).

[GapSubcube](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapSubcube.lean), [GapAlphabet](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapAlphabet.lean) and [GapCoordinates](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapCoordinates.lean) prove the counting argument.
[TripleSize](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TripleSize.lean) and [TriplePolynomial](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriplePolynomial.lean) prove the exact counts and threshold.
[TripleList](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TripleList.lean) supplies the simultaneous lists.
[TripleShort](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TripleShort.lean) applies the lower bound to the full input domain. Its stronger template result allows **any** observable map injective on the codes.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TripleLarge
lake env python3 -B ../../tools/witness-rigidity/replay.py TripleLargeAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/cnf/alphabet.py
~~~

The control checks 526,906 column and threshold combinations and 168 sets of dimension parameters. The small cubes include binary, ternary and four-letter alphabets and the empty set of coordinates.
