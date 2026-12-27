# Adding ranks across cuts of a product decomposition

Let $F:J^I\to K$ be a tensor on finitely many positions and letters over **any field**. A cut $S\subseteq I$ gives a matrix by taking the inputs on $S$ as rows and the remaining inputs as columns. Write $w(S)$ for its rank. A block $B$ **excludes products** if the span of its columns contains no nonzero vector of the form $\prod_{i\in B}a_i(x_i)$.

**Theorem.** Suppose $F$ is a sum of $R$ products of one-coordinate factors, allowing coefficients, shared factors, cancellation and zero terms. For any chain
\[
  S_0\subseteq S_1\subseteq\cdots\subseteq S_m
\]
such that each difference $S_{i+1}\setminus S_i$ excludes products,
\[
 R\ \ge\ \sum_{i=0}^m w(S_i).
\]
There is no exclusion condition on the starting cut. No symmetry, graded algebra or exchange of positions is needed. A version for ordinary prefixes uses the same matrices as the branching program theory.

For [tensors supported on permutations](matching/), a matching of exchanges suffices for an exponential lower bound.

## Why the dimensions add

Write $E_S\subseteq K^R$ for the span of the partial evaluations of all terms on inputs to $S$. Mask every coordinate of a term with an identically zero factor. Completing a partial evaluation in all possible ways gives a linear map with image dimension exactly $w(S)$. Call its kernel on $E_S$ the invisible subspace.

If $B$ is disjoint from $S$ and excludes products, fix any active term $t$. Its factor product on $B$ lies outside the column span. A linear functional on the block inputs vanishes on all columns but detects this product. Apply the functional to each term, obtaining a vector $d$ with $d_t\ne0$. Coordinatewise multiplication by $d$ sends $E_S$ into the invisible subspace of $E_{S\cup B}$ by distributivity.

**The multiplier can depend on the term.** For subspaces $A,D$ of $K^R$ suppose every coordinate used by $A$ has some diagonal multiplier mapping $A$ into $D$ and nonzero there. Then $\dim A\le\dim D$. Indeed, setting one such coordinate to zero drops both dimensions by one. The same multipliers act on the two smaller spaces. Induct. This gives
\[
  \dim E_{S\cup B}\ \ge\ w(S\cup B)+\dim E_S.
\]
Use $\dim E_{S_0}\ge w(S_0)$ and $\dim E_{S_m}\le R$.

The proof develops the evaluation-space argument of [Liu, Lemma 2.1](https://hexagonmath.org/pdf/2611.01113v1) directly for arbitrary tensors. Liu uses a common multiplier over an infinite field. The local argument allows the exclusion test over the original field. For instance the binary pencil spanned by $I$ and $\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$ consists of three invertible nonzero matrices and zero. Over a field containing a root $w$ of $w^2+w+1$, adding $w I$ to the second matrix gives rank one. Thus passing to an algebraic closure can change the hypothesis.

## How to test a block

For each block input $x$, find an input $z$ with proportional responses on every completion, specifically $F(x,y)=rF(z,y)$ for all $y$. Require some hybrid that takes each coordinate from $x$ or $z$ to have zero response on every completion. Then the block excludes products. A linear combination of columns nonzero at $x$ must also be nonzero at $z$. A pure product nonzero at both cannot vanish at their hybrid.

For example, exchange two positions within a block. If equal letters there are forbidden and exchanging the two scales responses by a factor independent of the completion, the hybrid with a repeated letter suffices. The formal theorem permits the proportionality and the hybrid to depend on $x$.

## Controls and limits

* Over the binary field take $A$ the line spanned by $111$ and $D$ the plane of even parity. Local multipliers $110,101,011$ work. No common multiplier is nonzero everywhere. Lean checks both facts.
* A nonzero constant tensor has rank one at every cut and one product term. The exclusion hypothesis fails. Adding even two cut ranks here would overstate the answer.
* [Independent tests](check.py) check all 256 pairs of subspaces in binary dimension three. Of 67 pairs satisfying local transfer, 66 have a common multiplier nonzero on the used coordinates. They also check the middle two-by-two split for all 65,535 nonzero binary tensors of shape $2\times2\times2\times2$. Add one to the middle rank for each side excluding products. The bound improves in 960 cases, with equality in 252 of them. Adding two unconditionally would overstate the true rank in 60,453 cases.

This theorem charges separate product terms. Reuse of a factor in many terms is allowed. A shared circuit can instead store a sum or product of partial expressions once and use it in many places. Expanding it to terms may be expensive. The theorem supplies no lower bound for unrestricted gate count.

## Verification

The [Lean modules](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use prefix `CutChain`.

| Modules | Results |
|---|---|
| Coordinates | Dimension transfer by locally nonzero multipliers |
| Cuts, Products, Readout | Separation, active terms and exact readout rank |
| Null, Sum, Prefix | Invisible subspaces, rank addition and prefix specialization |
| Switch, Pairs, Controls | Hybrid and exchange criteria, binary and constant controls |

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.CutChainControls
lake env python3 -B ../../tools/witness-rigidity/replay.py CutChainAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/permutations/chains/check.py
```
