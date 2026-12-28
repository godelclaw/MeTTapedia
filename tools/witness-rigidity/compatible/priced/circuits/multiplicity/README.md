# How many witnesses must a small verifier admit?

Fix a prime p. Suppose no circuit with total cost at most b counts the Boolean
function D modulo p. A family of small verifiers for the complement must then
have **one common negative input of D** on which every verifier has a positive
multiple of its assigned prime power of accepting words. The powers can differ.
For list distinctness, the counting lower bound of Weis conditional on the
OpenAI network bound makes the forced multiplicity grow as a power of log
input length even for a linear gate budget.

## Finite theorem

The Lean namespace is `Mettapedia.Combinatorics.WitnessRigidity.WitnessCount`.
A pool S supplies the visible Boolean functions on a nonempty input space.
Constants are free. The hypothesis `Floor S p D b` rules out an ordinary
AND, OR, NOT verifier whose number of gates plus number of auxiliary bits
is at most b and whose acceptance count is D modulo p on every input.
Intermediate gates may have any number of consumers. A `Bank` represents
exactly the full cube, once per bit string.

Let verifier i use sᵢ arbitrary binary truth tables with sharing and any finite
number of guesses. Write cᵢ(x) for its acceptance count. Choose qᵢ = p^rᵢ with
rᵢ a nonnegative integer. Set

    H(p) = 9 (1 + floor(log₂ p))
    C(q,s) = (q−1)(14s + 23) + 5.

If every cᵢ vanishes on D = 1 and

    5 + Σᵢ C(qᵢ,sᵢ) + H(p) ≤ b,

then some x with D(x) = 0 satisfies qᵢ | cᵢ(x) simultaneously
(`Floor.family`). Completeness on D = 0 makes each count at least qᵢ.
For a single verifier the initial 5 may be dropped (`Floor.gates`).
If a single complete verifier has ambiguity at most M ≥ 1, then

    b < C(pM,s) + H(p).

Indeed the first power of p above M is at most pM (`Floor.ambiguity`).
The complement also inherits a counting floor at budget n whenever
3n + 10 + H(p) ≤ b (`Floor.complement`).

### Why the threshold is linear in q

1. Over the prime field,
   Σ_{0 ≤ j < q} (−1)^j binom(c,j) = [q divides c].
   The first period follows from the binomial theorem. Vandermonde and
   the vanishing internal coefficients of (1+z)^q give period q.
   On the full membership cube the coefficients of the subset expansion
   are unique by induction on inclusion. Every degree up to
   min(q−1, universe size) occurs (`degree`). This statement concerns
   multilinear subset coefficients. It leaves gate optimality open.
2. Count each subset exactly once. Use q−1 slots, each with a flag and
   an m-bit word. Active slots form a strictly increasing prefix of accepted
   words. Every inactive slot holds the zero word. Adjacent comparisons
   suffice. The sign is the parity of the active count. For a t-gate
   AND, OR, NOT verifier, the signed price is
   (q−1)(t+9m+14)+5. This includes m+1 guesses, t+8m+9 acceptance
   gates and four parity gates per slot. The five extra gates pay for AND
   and XOR when multiplying two counters (`count_test`, `combine`).
3. A product counts independent tuples of subsets on the **same x**.
   Convert the final sign to an ordinary count with 1+floor(log₂ p)
   extra bits. Accept one extra code for a positive term and p−1 codes
   for a negative one (`to_modular`). If no negative input passes every
   test, this product computes D modulo p within the excluded budget.
4. A single-output binary circuit of size s has at most s+1 raw wires in
   its backwards cone. Fix every other guess bit to zero. Each old count
   equals the reduced count times a fixed power of two (`factor`).
   Zero is preserved both ways. Divisibility of the reduced count implies
   divisibility of the original even at p = 2. The reverse can fail.
   Each binary table costs at most five AND, OR, NOT gates by expanding
   on one input. Substitution of t = 5s and m ≤ s+1 gives C.

This uses the classical connection between prime powers and binomial
counts. See [Beigel and Gill](https://www.sciencedirect.com/science/article/pii/030439759290084S),
Theorem 30, and the [formal complexity-class version](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Complexity/Classes/ModP/PrimePower.html).
The finite calculation here keeps the cost as the power grows, removes
unused bits in the needed direction and forces a common input.

## List application and the external assumption

Take t lists, each containing 2^w words of 2w bits. D asserts pairwise
distinctness within each list. N = t (2^w · 2w). The Lean input pool
consists of the individual bits. `all_bits` shows that every one matters.
`collision` and `many` use the explicit hypothesis `ListFloor p t w h`
with b = hN. For example, given s ≤ cN it suffices that
C(q,c) + H(p) ≤ h to force a positive multiple of q.

The following asymptotic specialization uses an external lower bound.
Assume [OpenAI's many-list network bound](https://github.com/openai/math),
Theorem 2.2 over the prime field, in the form
[stated here](https://github.com/danielweis/list-distinctness-circuits/blob/eea4c995b8693f510be51cb685765864863046fb/main.tex#L44-L49).
For sufficiently large w and 1 ≤ t ≤ 2^w the volume exceeds N w^σ for
a fixed σ > 0. [Weis's counting corollary](https://github.com/danielweis/list-distinctness-circuits/blob/eea4c995b8693f510be51cb685765864863046fb/main.tex#L141-L161)
gives the single-list case. The same translation works on t lists.
Fold constant inputs into binary tables and duplicate a pin for unary gates.
An output wire alone cannot give dependence on all N bits. Trim unused gates.
For a counting circuit with a gates and m witness bits there are at most
2a−N+2+2m trivalent or lower-degree vertices after joining repeated uses
with equality and summing out witnesses, including a factor two for an
unused guess. For fixed data and guesses the gate and copy constraints
force a unique internal evaluation. The output pin contributes its Boolean
value. Volume is at most 5(a+m) for N ≥ 3. Thus b = floor(N w^σ / 5)
is valid, and one can take h = floor(w^σ / 5).

In particular for a fixed number of linear-size complete collision
verifiers take each qᵢ to be the largest power of p below a sufficiently
small constant times w^σ. On a common list input with a repetition every
verifier admits Ω(w^σ) witnesses. For t = 1 this is Ω((log N)^σ).
Linear size is meaningful here. Two guessed indices and two multiplexers
suffice to exhibit a repetition. The quantitative network estimate above
is external to this development. The related deterministic superlinear
[Lean statement by Weis](https://github.com/danielweis/list-distinctness-circuits/blob/eea4c995b8693f510be51cb685765864863046fb/CircuitLowerBound.lean#L842-L846)
has a different conclusion from the modular hypothesis. Neither external
development is imported here. This leaves polynomial-size computation open.

## Checks

From the repository root run `python3 -B tools/witness-rigidity/compatible/priced/circuits/multiplicity/check.py`.
The independent control enumerates 5,065 padded rows, inverts 23 filters
on a 12-bit membership cube, checks 27,000 joint tests and enumerates
all 65,536 four-word inputs at w = 2. The unordered equal pairs and
positions repeating an earlier word have possible joint counts
(0,0), (1,1), (2,2), (3,2), (6,3). Thus no repeated list at that size
achieves divisibility by 4 and 2 respectively. The floor is essential.
Other controls break canonical padding, distinctness or the prime-power
condition.

From `lean/mettapedia` run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.WitnessCountScale
lake env python3 -B ../../tools/witness-rigidity/replay.py WitnessCountAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```
