# How much advice selects a wire?

At length n there are M input coordinates. A target i asks for the
i-th input bit. Every such circuit costs zero binary and zero NOT gates
in [GateBudget](../restrict). A program receives the whole input, and one
advice symbol chosen with knowledge of the target and length **before**
the input is drawn. It may use any internal computation, any sharing,
and randomization. Measure success separately for each target under
uniform inputs.

The problem here is how much information must be supplied to choose
the projection, even though its circuit is free. We give exact finite
and asymptotic tests. The asymptotic counterexamples can depend on the
entire list of candidate programs. They imply no explicit language
lower bound or P versus NP separation.

## From prediction to an exact capacity

Write a bit as a sign and represent the prediction by its conditional
mean in [−1,1]. Success at least $(1+δ)/2$ is equivalent to correlation at
least δ. On a group of k coordinates the maximum possible *minimum*
correlation with the k targets is

$$
b(k) = 2^{1-k} {k-1 \choose \lfloor(k-1)/2\rfloor}.
$$

Indeed the total correlation is bounded by the mean absolute value
of their sum. Majority attains it and gives each target the same
score by symmetry. Pairing inputs differing in just the target bit,
only one layer of the other k−1 bits contributes. This is the familiar
majority calculation for [classical one-bit random access
codes](https://arxiv.org/abs/0810.2937). Here the selectable symbol
travels from the party knowing the coordinate to the party holding the
bits. Each symbol selects a response table.

Let C(M,δ) be the largest k up to M passing this test, or zero when
none passes. The formula, including the limiting cases, is proved
in `ProjectionAdvice.formula`. No response, randomized or deterministic,
can serve a larger set. Every set of size at most C can be served by its
own majority. With unrestricted advice of q possible values, all targets
are covered exactly when $M\le q C(M,δ)$.

| Required success | Maximum group size, capped at M |
|---|---:|
| Above 75%, up to 100% | 1 |
| 75% | 3 |
| 68.75% | 5 |
| 50% | M |

## Eligibility and prices

Allow target i to use only symbols in $R_i$. Each symbol a can have
its own threshold $δ_a$. A single program can meet every target's
requirement exactly when **every** subset S of targets satisfies

$$
|S|\le \sum_{a\in\bigcup_{i\in S}R_i} C(M,δ_a).
$$

Necessity follows by covering S with the sets served by those symbols.
For sufficiency give a its indicated number of slots and apply Hall's
theorem. The matched groups each have a deterministic majority rule.
This is `ProjectionAdvice.hall_iff`. For k programs, where any of
them can serve a given target, multiply the right hand side by k
(`bundle_iff`). Two targets restricted to the same unit-capacity
symbol can fail even in a system with unused capacity elsewhere.

## Two different diagonal statements

Fix a schedule of these finite problems with at least one target at
each length. Consider the following assertions, each quantified over
**every countable catalogue** of programs. Each program is a sequence
of menus, one per length. In particular these assertions cover any
specified list of uniform machines. The sequence of target projections
may be required to extend any given finite prefix.

* A sequence exists that defeats each fixed program at arbitrarily late
  lengths iff the one-program inequality fails at arbitrarily late
  lengths. Allocate an increasing subsequence of bad lengths to each
  program.
* A sequence exists that defeats each fixed program at **every**
  sufficiently large length, with a threshold depending on the program,
  iff for each k the k-program inequality fails at every sufficiently
  large length. At length n take the largest k up to n
  for which k programs cannot cover. Choose a target missed by the first
  k programs. The prefix length diverges.
  Conversely, if k programs can jointly cover infinitely often, assemble
  k sequences of such menus. At least one succeeds infinitely often
  against any proposed target sequence.

The general proofs `AdviceDiagonal.often_iff` and `tail_iff` work for
arbitrary success relations. The finite inequalities give the concrete
criteria `ProjectionAdvice.often`, `tail`, `sparse` and `persistent`.
The converses quantify over arbitrary catalogues and can choose
noncomputable sequences of menus. They do not assert that a particular
catalogue of machines contains those sequences.

For M = n+1 and required success above 75%, exactly n symbols give the
first property and fail the second. Two menus can cover every length
with n positive. Sublinear alphabet size gives the second property.
With M symbols a single decoder succeeds perfectly. These are counts
of possible advice strings. An exact ℓ-bit string gives $2^ℓ$ symbols.
[Exact length can itself reveal information](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Complexity/Classes/Advice/LengthComparison.html)
when the length schedule is hidden. Here it is fixed and available
to the decoder. Compare the [ordinary circuit and advice
equivalence](https://cs-people.bu.edu/mbun/courses/535_F23/lectures/lec13.pdf).

## The model boundary

`wires` exhibits the zero-gate circuits and the simultaneous failures
under a sublinear alphabet. `change_order` shows why a free input
permutation depending on the target would solve the problem by putting
the chosen wire first. The same issue arises with hidden target-specific
preprocessing or a separately chosen program index.

Every finite sequence of wire choices extends to a finite patch of
the default first-wire program. Thus any property whose failure has a
finite witness in the sequence of lengths, and which accepts all finite
patches of a fixed program, accepts every sequence (`AdviceDiagonal.dense`).
Uniformity requires control over how choices across lengths are produced.
The diagonal choices here need not be computable.

## Verification

Run `python3 -B check.py` here. It checks all 65,812 deterministic
response tables on one through four bits, all nonempty target subsets,
and 5,620 restricted two-symbol problems through three bits. Direct
enumeration and the capacity inequalities both accept 1,707 of them.

From `lean/mettapedia` run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AdviceDiagonalDensity Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdviceWires
lake env python3 -B ../../tools/witness-rigidity/replay.py ProjectionAdviceAudit AdviceDiagonalAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```
