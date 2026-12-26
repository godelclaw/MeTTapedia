# Every cut has width one. How wide must one computation be?

Fix $q\ge1$ and $h\ge1$. An observer sees a word of length $4h$ over an alphabet $E$ of size $q$. Its answer is an element of a commutative ring. An ordered computation multiplies one $w\times w$ matrix per letter position and returns a fixed entry of the product. Each position may use arbitrary matrices depending on the letter seen there. Its width is $w$.

**The largest possible minimum width is $q^h$ among tables admitting a one-coordinate factorization at every cut.** The upper bound needs only the middle cut. A single integral domain for the entire sequence of lengths attains it in every reading order, even when **every bipartition** admits a one-coordinate factorization. Over a [Bézout ring](../prefixes#when-independent-cut-factorizations-compose) the maximum under the same hypothesis is one.

For example, there is a table on 16 binary letters for which each split has a one-coordinate explanation. Any product that works on the whole word needs 16 states. In this example even a computation with unlimited work inside three successive blocks of lengths 4, 8 and 4 needs at least 16 states at one of their two boundaries.

## Why this is the maximum

Factor the middle cut as $f(xy)=l(x)r(y)$ with $|x|=|y|=2h$. An arbitrary table $l$ on $2h$ letters can be implemented with one state for each $h$-letter word. Put $B_{uv}=l(uv)$. For a half-word $u$, a product of $h$ diagonal tests is the projector $D(u)$ selecting $u$. With $J$ the all-ones matrix, every entry of

$$
J D(u) B D(v) J
$$

equals $l(uv)$. Absorb $J,B,J$ into neighbouring layers, which exist since $h>0$. Use the same construction for $r$. A single matrix with a one linking the selected end state to the next start state and zeros elsewhere multiplies the two scalar answers. Absorb it into the next layer. This works over any commutative ring.

## One domain for all lengths

Let $K$ be any field, and set

$$
D=K[Y_{i,a}: i\in\mathbb N,\ a\in E],\qquad R= K + X D[X]\ \subseteq D[X].
$$

The constant coefficient in $X$ of an element of $R$ must be a scalar in $K$. This is a polynomial [pullback construction](https://www2.math.uconn.edu/~glaz/Publications_Selected%20Articles/Prufer_Conditions_in_Commutative_Rings_AJSE.pdf#page=15). Use the table

$$
f(x)= X^2\prod_{i=0}^{4h-1}Y_{i,x_i}.
$$

The output uses a squarefree product of $4h$ position variables and has total degree $4h+2$. For any subset of the positions, place the corresponding factors on one side and all other factors on the other side. Multiply **each** side by $X$. Both entries belong to $R$ and their product is exactly $f(x)$. The position labels stay attached to their letters under reordering.

## A three-block test

Let $\pi:R\to K$ and $\tau:R\to D$ be linear maps such that
$\tau(abc)=0$ whenever $\pi(a)=\pi(b)=\pi(c)=0$. Suppose a table $F$ has linearly independent readings $\tau(F(u,v,z))$ over all triples. If

$$
F(u,v,z)=\sum_{i=1}^{s}\sum_{j=1}^{t} L_i(u)B_{ij}(v)T_j(z)
$$

then **at least one** of $|U|\le s$, $|V|\le st$, $|Z|\le t$ holds.

Suppose all three fail. A nonzero linear combination of the $u$ rows simultaneously kills the $s$ scalar readings $\pi(L_i)$. Do the same independently for the $st$ middle entries and the $t$ last entries. Contract the table against the product of those three coefficient vectors. Every summand factors into three elements of $\ker\pi$, so applying $\tau$ gives zero. But a product of three nonzero vectors has a nonzero coordinate, contradicting independence of the readings.

Take $\pi$ and $\tau$ to read degrees zero and two in $X$. Three factors with zero scalar reading are all divisible by $X$ in $D[X]$, so their product has zero degree-two reading. The outputs have independent readings. For each word $x$, send $Y_{i,a}$ to one when $a=x_i$ and to zero otherwise. This evaluation selects exactly the monomial of $x$.

Now split the positions into lengths $h,2h,h$. The three cardinalities are $q^h,q^{2h},q^h$. Hence $\max(s,t)\ge q^h$. The argument counts the middle block's full $st$ possibilities and allows arbitrary sharing within each block.

## What changes the answer?

* Over $D[X]$ one state suffices. Put $X^2$ into the first letter factor. The other individual $Y$ factors become legal. The output table itself has not changed.
* The domain $R$ is fixed but has infinitely many generators. For example, the ideal of elements with zero scalar reading maps onto $D$ by taking the linear coefficient in $X$, and multiplication acts on that coefficient through $K$. A finite set of ideal generators could span only a finite-dimensional image.
* The same lower bound applies if the program must use the subalgebra generated over $K$ by the finitely many factors $X\prod_{i\in S}Y_{i,x_i}$ needed at that length. Every cut and the upper-bound construction still use legal elements. This finite-type version changes the ring with the length. The fixed-domain result is the one formalized here.
* There is no Boolean circuit lower bound here. Both the coefficient algebra and the model of composition matter. In particular the proof allows free arbitrary elements of $R$ at a transition, and charges only for states. A model that supplies the answer as a new constant per whole input would bypass the ordered product.

The field comparison is the classical [tensor-train unfolding theorem](https://epubs.siam.org/doi/10.1137/090752286) and the [coefficient matrix method for ordered algebraic branching programs](../prefixes). Over rings the single-cut invariant used here is [inner rank](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/cohnfr.pdf#page=309), the minimum number of coordinates in an actual matrix factorization. The example separates even these factorizations from a single ordered realization. Vanishing minors alone would give a weaker hypothesis.

## Verification

The [Lean modules](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use the prefix `CutGap`. The [audit](../../../CutGapAudit.lean) lists 41 results.

| Dependency | Main statement |
|---|---|
| Contraction → Blocks → Lower | Scalar cancellation, the three-block obstruction and the ordered width bound |
| Lower → Readings → Cuts | Polynomial subalgebra, cubic vanishing, one-coordinate factors for all subsets |
| Lower → Wiring → Lookup | Absorbing constant matrices, joining products and arbitrary half-word tables |
| Cuts + Lookup → Exact | Universal upper bound and equality criterion |
| Exact → Squarefree → Extension | Independent words, arbitrary permutation, domain instance and collapse after extension |

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.CutGapExtension
lake env python3 -B ../../tools/witness-rigidity/replay.py CutGapAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/coherence/check.py
```

The [independent control](check.py) constructs sparse transition matrices, counts successful paths with multiplicity and compares the resulting monomials with the direct formula. It checks 1,059 words across 29 cases, 139,824 bipartition entries, every order for length four on a binary alphabet and all 256 binary patterns of scalar readings for the smallest three-block test. It also checks a collision when position labels are reused.
