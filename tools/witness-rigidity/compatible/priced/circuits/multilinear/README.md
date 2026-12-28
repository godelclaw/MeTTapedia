# Which repetitions make Boolean agreement cheap?

Consider two tests on an m by m matrix of bits. The first asks whether
every row and column has a 1. The second asks whether the ones **are**
the directed edges of a single cycle visiting all m vertices. The tests
have small circuits. When exactly m bits are set, the accepted supports
enumerate the permanent and the directed Hamiltonian cycle polynomial
respectively. Both tests reject every lighter input.

Consider a shared arithmetic circuit that agrees with either test just
through weight m. What must it do differently from a circuit for the
corresponding formal polynomial? A quantitative answer is possible
using the signed marginal equations from [local agreement](../../agreement/signed).
It constrains the polynomial **after all cancellations**, without assumptions
on its degree or on the syntactic use of any variable.

## A consequence stated entirely at finite size

Let m ≥ 16. Use addition and multiplication with arbitrary constants in
a field, counting every input and constant gate. Suppose the corresponding
formal polynomial costs more than

    m^(4r + c + 4)

gates. For every circuit of size at most m^c agreeing with the Boolean
test through weight m, and every set U of at most r floor(log₂ m) matrix
positions, **some nonzero monomial involves at most m positions and
repeats more than r distinct positions outside U**. Repeating means
an exponent of at least two. The multiplicities can be arbitrarily large.

For r ≥ 1 we can successively choose 1 + floor((floor(log₂ m))/2)
pairwise disjoint sets of r+1 positions, each repeated together in a
monomial on at most m positions. This need not give distinct monomials.
The Lean theorems are `cycle_escapes`, `perm_escapes` and `Escapes.half`
in the namespace `Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice`.

For example, conditionally on the lower bound in
[Anthropic's Statement.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/Statement.lean#L18-L41),
take a fixed c and r a sufficiently small positive constant times
(log₂ m)^(1/3), rounded down. Then the result holds for all large m
over each fixed characteristic for the cycle test, and outside
characteristic two for the row and column test. This gives many disjoint
sets even after allowing polynomial-size shared computation. The
[external proof and its checks](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/README.md)
are separate from this development. The local implications have explicit
finite hypotheses. `cost_iff`, `gate_iff` match the indexing convention
of that statement, including charging constants, padding shorter circuits,
and allowing repeated reads and arbitrary fan-out.

## The transfer theorem

Write a polynomial as a sum of monomials in variables V over a commutative
ring. For an exponent vector d let S(d) be its support and D(d) the positions
whose exponent is at least two. Fix a weight k. Let F be any downward closed
family containing D(d) for every nonzero term with |S(d)| ≤ k.
The least such F is `footprint k f`. It can include repeats on a support
where the final Boolean value vanishes.

**Weighted criterion.** Choose weights w(T) in the ring for subsets T of V.
For each T partially multilinearize in the variables T by interpolating
at 0 and 1, obtaining R_T f. Form the sum of w(T) R_T f.
For 0 ≤ k ≤ |V| its degree k part gives

    Σ_{|S|=k} f(1_S) ∏_{i∈S} x_i

for every covered polynomial vanishing at all lighter Boolean inputs
if and only if

    Σ_{T ⊇ D} w(T) = 1    for every D ∈ F of size ≤ k.

Here `recovers_iff` quantifies over all these polynomials. A fixed
polynomial can allow extra cancellations. For k = 0 the empty probe
still tests the total weight.

* On a monomial the effect of T depends only on T ∩ D. After pushing
  the weights forward to intersections with D, all upper sums agree with
  unit mass on D. Descending induction gives equality, so that monomial
  contributes exactly its full Boolean reduction. A support larger than k
  stays above degree k after any reduction.
* On input 1_S the polynomial sums the coefficients with support
  contained in S. Vanishing on all proper subsets identifies its aggregate
  coefficient at S with the evaluation there.
* Conversely, extend any allowed D to a k-set S and use the monomial
  supported on S with precisely D doubled. The degree k part survives
  exactly when T contains D. Evaluation at all ones reads the missing
  equation. No assumptions on field size or interpolation points are needed.

The integer Möbius coefficients of [SignedMarginal](../../agreement/signed)
solve all the equations and reduce in every characteristic. If weights
are confined to F and every face has size at most k the solution is
unique. Extra masks can help. For n ≥ 2 and the proper subsets of an n-set in
characteristic zero all these coefficients have magnitude one. Their
weighted cost is 3^n−2^n, while interpolating the full set costs 2^n.
The collapse is exponential even though we added just one face.

### Gate accounting

Define W = Σ_{w(T) ≠ 0} 2^|T|. Interpolating a single variable costs
at most 2s + 9 gates, starting with a circuit of size s. The two
restrictions keep the sharing of their respective originals. Multiplication
by the weight and summation give at most W(s+9)+1 gates. Simultaneously
construct all degrees through k of every old gate by truncating the
convolution at products. The final bound is

    (W(s+9)+1)(k+1)(2(k+1)+1).

This is a nonuniform construction given the weights. Computing an optimal
schedule or finding the support of an arbitrary circuit is outside the
theorem. The finite masks can be chosen in advance from any certified
upper family. `Cost.weighted` gives the ring-dependent bound.
`transfer` uses the nonzero integer weights and accepts a prescribed
truth table through weight k.

For a nontrivial ring a balanced schedule pays at least the number of
required faces, since each nonzero mask pays for its whole powerset.
It also pays for every extra copy of the empty set. When the empty face
is required the first bound is attained exactly for a single mask with
its whole powerset as family (`Balanced.tight`, `single_work`).
These lower bounds concern this interpolation measure. They allow for
other ways to construct a circuit.

For the escape theorem take F to consist of sets with at most r positions
outside U. Pushing the radius-r weights forward by adjoining U gives the
required upper sums. The integer bill is at most

    2^|U| Σ_{j=0}^r binom(m²,j) 2^j.

It is bounded by the cost of the same ternary marginal observer times
2^|U|. The radius factor is at most m^(3r), and 2^|U| ≤ m^r. The
remaining costs fit in m^(c+4) by `budget_bound`. If no escaping monomial
exists, extraction contradicts the given floor.

## Two witnesses and a proof-complexity obstruction

`cover_cost` and `cover_eval` give a quadratic representative over every
commutative ring by taking products for AND and using one minus a product
of complements for OR. For the second test, exclude pairs of outgoing
edges in one row. On a permutation matrix propagate one marked vertex
for m−1 steps. Test whether every vertex was visited. `walk_cost` stores
all marked vectors with cubic total cost. The permutation check absorbs
every non-permutation input, so `recognizes` holds on the entire cube,
including one vertex. The construction uses a specified root.

The map `canonical` gives the unique multilinear representative. Its
degree m part is the corresponding enumerator. Thus a formal floor above
s(m+1)(2(m+1)+1) implies a multilinear polynomial requiring more than
s gates but with a quadratic or cubic circuit agreeing at all Boolean
points (`cover_gap`, `cycle_gap`). This recovers the classical distinction
between formal and functional hardness. [Hrubeš, Theorem 1 and Section 3](https://users.math.cas.cz/~hrubes/PDFs/Mult.pdf)
already derives hardness of multilinearization, even of monotone 2-CNFs,
and recalls Strassen's homogeneous extraction. Here the additional
constraints are the exact correction criterion and the disjoint sets of
repetitions forced even under sparse agreement.

For the Ideal Proof System (IPS) over the two-element field, three separate
issues arise.

1. A multilinear polynomial requiring more than one gate takes both
   Boolean values. Any faithful encoding of either value as a system of
   equations has a common root. `no_refutation` applies to arbitrary
   polynomial certificates, including nonlinear ones, and allows auxiliary
   variables. Only extension of satisfying assignments is needed.
2. On the Boolean cube, if f g = 1 over this field, g agrees with the
   constant 1. More generally, suppose n equations have no common Boolean
   root and all their left sides are computed by a shared circuit of
   size s. Multipliers formed by the previous factors (1−fᵢ) give the
   pointwise identity Σ bᵢ fᵢ = 1. All prefix multipliers together cost
   at most s+1+5n gates (`first`).
3. The formal telescoping identity leaves the product of all (1−fᵢ) as
   residual. Justifying its vanishing by a short formal derivation from
   Boolean axioms is a separate obligation. For x and 1−x the residual
   is x(1−x), already nonzero as a formal polynomial. No IPS size bound
   or converse to Grochow–Pitassi follows from this pointwise argument.

Compare [Forbes, Shpilka, Tzameret and Wigderson](https://arxiv.org/abs/1606.05050)
on functional lower bounds and [Hakoniemi, Limaye and Tzameret, Section 7](https://arxiv.org/pdf/2412.20114#page=56)
on the Boolean-instance barrier. These results leave unrestricted Boolean
circuit complexity and P versus NP open.

## Verification

Run `python3 -B tools/witness-rigidity/compatible/priced/circuits/multilinear/check.py`
from the repository root. The independent checks cover 66,066 directed
graphs with loops on one to four vertices, all 6,817 weight assignments
on three variables over the two smallest fields, and 27,026 low-degree
tests. The polynomial xy + x² − x warns against discarding smaller
supports when extracting degree two. That extra x² is invisible on the
Boolean cube after cancellation with −x.

From `lean/mettapedia` run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.BooleanSlicePacking Mettapedia.Combinatorics.WitnessRigidity.BooleanSlicePrice
lake env python3 -B ../../tools/witness-rigidity/replay.py BooleanSliceAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```
