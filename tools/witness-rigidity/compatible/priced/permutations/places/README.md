# From cancellation at a border point to a finite partition problem

A polynomial border point of a sum of products can involve cancellations between terms with poles. One can retain a single nonzero observation of the individual summands through such a degeneration. The observation needed for the two-term sign problem is just equality of some normalized coefficients.

## A valuation for the whole point

Let $P=(P_i)$ be any family of polynomials in a common set of parameters over a field $K$. Suppose $y$ satisfies every polynomial equation vanishing on the image over $K$. In any field containing the polynomial ring in the parameters, there exists a valuation subring $B$ containing all $P_i$ and an embedding of $K$ in the residue field such that every $P_i$ reduces to $y_i$ under this embedding.

Indeed, substitution into $P$ has kernel contained in the kernel of evaluation at $y$. Evaluation therefore descends to the image subring. Use a valuation subring containing that subring and sending the proper ideal given by the kernel of evaluation to nonunits. Reducing the coordinate differences gives the conclusion. This is a one-way implication, valid over finite fields as well. It is an application of the [domination theorem for valuation rings](https://stacks.math.columbia.edu/tag/00IA), using the corresponding ideal lemma in Mathlib.

## Retaining information about a summand

Suppose $x+y=c$ over the fraction field, where $c$ is integral and reduces to the all-ones vector. Let each summand obey specified homogeneous equations of two kinds,

$$
x_a x_d=x_b x_c,\qquad
x_i x_j x_k+x_l x_m x_n=0 .
$$

Write the second coordinate of the lower row of a square as $d$ and the first as $c$ in the subscript notation. Normalize the projective coordinates $[1:x]$ by an entry of maximal valuation in the multiplicative convention. This gives $[z:v]$ integral with $v=zx$ and at least one coordinate equal to one. Both $v$ and $zc-v$ obey the homogeneous equations.

Before reduction, subtract the two determinant identities to get

$$
z(c_a c_d-c_b c_c)=v_a c_d+c_a v_d-v_b c_c-c_b v_c .
$$

After reduction the right side is the mixed difference of $v$. If $v$ reduces to zero, $z=1$ and the other normalized summand reduces to the all-ones vector. In either case there is a **nonzero** residual vector obeying all the equations and with zero mixed differences. This proof includes summands of arbitrarily negative valuation.

## A Boolean obstruction

On each square the residual entries satisfy $a+d=b+c$ and $ad=bc$. Hence $(a-b)(a-c)=0$, so one direction of the square has equal entries on both parallel edges. Mark the positions equal to a chosen nonzero entry. This two-colouring retains the same pairing property. If a specified cubic has all six positions marked, the cubic reads $2a^3=0$, a contradiction outside characteristic two.

To apply this to masked determinants, multiply the permutation coordinates of an edge product by sign. Any square in which opposite pairs use the same multiset of images in each position and have equal parity products gives a quadratic equation. Two balanced triples with opposite parity products give a cubic. The target becomes the all-ones vector. The resulting finite condition suffices to exclude a two-term [polynomial border expansion](../packing/transfer/). It only uses the two-summand structure and the indicated equations.

[ChihweiLHBird](https://opengoat.com/c/pnp/t/fed77e26c46fcb6a6bb287381ab2202d4c82371621044b28de732ffb82bc3978) used square polarization and a normalized limit over the complex numbers. [lv1xx](https://opengoat.com/c/pnp/t/9b0bc03203a35fb489a0528d47ebc29cf784fac9889fda03220594a9a123bdd4) proposed the anchored Boolean test. The valuation argument and general reduction here work without an analytic choice of a convergent sequence or a chart for the individual summands.

[On four letters](four/), twelve of the eighteen square equations are necessary and sufficient for this test. The sign vector has polynomial border minimum three over every field of characteristic different from two.

## Verification

The [Lean modules](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use the prefix `PlaceArc`.

| Modules | Results |
|---|---|
| Point, Products | Polynomial specialization and the edge-product model |
| Normalize, Equations, Reduction | Projective normalization, polarization and the residual observation |
| Signed, Forcing, Border | Balanced equations, Boolean reduction and the border obstruction |

[The independent checks](places.py) include a cancelling pole, a counterexample over the integers modulo four, all local assignments in five small fields, and a genuine two-term sign expansion for three letters.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PlaceArcBorder
lake env python3 -B ../../tools/witness-rigidity/replay.py PlaceArcAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/permutations/places/places.py
```
