import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Signed log-determinant jets under changes of frame

The two terms of the second log-determinant variation may each change under
a moving similarity. Their difference is invariant. The identities use a
two-sided inverse and ordinary trace, and apply to real and complex frames.
The signed inverse variation also has an invariant marked trace for any
projection commuting with the moving frame generators.
-/

set_option autoImplicit false

namespace Mettapedia.Analysis.MatrixLogDetJets

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The signed second log-determinant variation, with inverse matrix `C`
and first and second jets `D` and `E`. -/
def secondVariation (C D E : Matrix ι ι R) : R :=
  trace (C * E) - trace ((C * D) * (C * D))

private lemma inverse_mul_commutator (C K A : Matrix ι ι R) (hCK : C * K = 1) :
    C * ⁅A, K⁆ = C * A * K - A := by
  rw [LieRing.of_associative_ring_bracket, Matrix.mul_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc C K A, hCK, Matrix.one_mul]

/-- A commutator contact equals its ordered insertion in the quadratic trace. -/
theorem trace_commutator_eq_insertion (C K A D : Matrix ι ι R)
    (hCK : C * K = 1) (hKC : K * C = 1) :
    trace (C * ⁅A, D⁆) = trace ((C * ⁅A, K⁆) * (C * D)) := by
  rw [inverse_mul_commutator C K A hCK, Matrix.sub_mul, trace_sub,
    Matrix.mul_assoc (C * A) K, ← Matrix.mul_assoc K C D, hKC, Matrix.one_mul]
  rw [LieRing.of_associative_ring_bracket, Matrix.mul_sub, trace_sub,
    ← Matrix.mul_assoc C A D, trace_mul_cycle' C D A]

/-- The trace of the first jet of a pure frame change vanishes. -/
theorem trace_inverse_mul_commutator_eq_zero (C K A : Matrix ι ι R)
    (hCK : C * K = 1) (hKC : K * C = 1) :
    trace (C * ⁅A, K⁆) = 0 := by
  rw [inverse_mul_commutator C K A hCK, trace_sub,
    trace_mul_cycle C A K, hKC, Matrix.one_mul, sub_self]

/-- The separate traces of a pure frame change are equal, including their
quadratic term. -/
theorem trace_double_commutator_eq_square (C K A : Matrix ι ι R)
    (hCK : C * K = 1) (hKC : K * C = 1) :
    trace (C * ⁅A, ⁅A, K⁆⁆) = trace ((C * ⁅A, K⁆) * (C * ⁅A, K⁆)) :=
  trace_commutator_eq_insertion C K A _ hCK hKC

/-- A smooth similarity through the identity with generator `A` and
generator derivative `A'` adds the displayed commutators to the two jets.
All their contributions cancel in the signed variation. -/
theorem secondVariation_moving_similarity (C K D E A A' : Matrix ι ι R)
    (hCK : C * K = 1) (hKC : K * C = 1) :
    secondVariation C (D + ⁅A, K⁆)
        (E + (⁅A, D⁆ + ⁅A, D⁆) + ⁅A, ⁅A, K⁆⁆ + ⁅A', K⁆) =
      secondVariation C D E := by
  simp only [secondVariation, Matrix.mul_add, Matrix.add_mul, trace_add]
  rw [trace_commutator_eq_insertion C K A D hCK hKC,
    trace_double_commutator_eq_square C K A hCK hKC,
    trace_inverse_mul_commutator_eq_zero C K A' hCK hKC,
    trace_mul_comm (C * D) (C * ⁅A, K⁆)]
  abel

/-- The second jet of the negative inverse, with inverse at the base point
`C` and the first and second jets `D` and `E` of the original matrix. -/
def negativeInverseSecond (C D E : Matrix ι ι R) : Matrix ι ι R :=
  C * E * C - (C * D * C * D * C + C * D * C * D * C)

private lemma inverse_sandwich_commutator (C K A : Matrix ι ι R)
    (hCK : C * K = 1) (hKC : K * C = 1) :
    C * ⁅A, K⁆ * C = -⁅A, C⁆ := by
  rw [inverse_mul_commutator C K A hCK, Matrix.sub_mul,
    Matrix.mul_assoc (C * A) K C, hKC, Matrix.mul_one,
    LieRing.of_associative_ring_bracket, neg_sub]

private lemma commutator_mul_sandwich (A C D : Matrix ι ι R) :
    ⁅A, C * D * C⁆ = ⁅A, C⁆ * D * C + C * ⁅A, D⁆ * C + C * D * ⁅A, C⁆ := by
  simp only [LieRing.of_associative_ring_bracket]
  noncomm_ring

/-- Commutator insertions into a resolvent pair combine into an exterior
commutator. This is the entrywise version of cyclic cancellation. -/
theorem inverse_sandwich_commutator_eq (C K A D : Matrix ι ι R)
    (hCK : C * K = 1) (hKC : K * C = 1) :
    C * ⁅A, D⁆ * C -
      ((C * ⁅A, K⁆ * C) * D * C + C * D * (C * ⁅A, K⁆ * C)) =
        ⁅A, C * D * C⁆ := by
  rw [inverse_sandwich_commutator C K A hCK hKC, commutator_mul_sandwich]
  noncomm_ring

/-- The second jet of the negative inverse transforms by exterior
commutators. The same addition applies to any scalar-shifted resolvent by
using the shifted matrix as `K`. -/
theorem negativeInverseSecond_moving_similarity (C K D E A A' : Matrix ι ι R)
    (hCK : C * K = 1) (hKC : K * C = 1) :
    negativeInverseSecond C (D + ⁅A, K⁆)
        (E + (⁅A, D⁆ + ⁅A, D⁆) + ⁅A, ⁅A, K⁆⁆ + ⁅A', K⁆) =
      negativeInverseSecond C D E +
        (⁅A, C * D * C⁆ + ⁅A, C * D * C⁆) - ⁅A, ⁅A, C⁆⁆ - ⁅A', C⁆ := by
  let J := ⁅A, K⁆
  let cross := C * ⁅A, D⁆ * C - ((C * J * C) * D * C + C * D * (C * J * C))
  let square := C * ⁅A, J⁆ * C - ((C * J * C) * J * C + C * J * (C * J * C))
  have cross_eq : cross = ⁅A, C * D * C⁆ := inverse_sandwich_commutator_eq C K A D hCK hKC
  have square_eq : square = -⁅A, ⁅A, C⁆⁆ := by
    dsimp only [square, J]
    rw [inverse_sandwich_commutator_eq C K A ⁅A, K⁆ hCK hKC,
      inverse_sandwich_commutator C K A hCK hKC, lie_neg]
  calc
    _ = negativeInverseSecond C D E + (cross + cross) + square + C * ⁅A', K⁆ * C := by
      dsimp only [negativeInverseSecond, cross, square, J]
      noncomm_ring
    _ = _ := by
      rw [cross_eq, square_eq, inverse_sandwich_commutator C K A' hCK hKC,
        sub_eq_add_neg, sub_eq_add_neg]

private lemma trace_weighted_commutator_zero (P A Z : Matrix ι ι R) (hPA : P * A = A * P) :
    trace (P * ⁅A, Z⁆) = 0 := by
  rw [LieRing.of_associative_ring_bracket, Matrix.mul_sub, trace_sub,
    ← Matrix.mul_assoc P A Z, hPA, Matrix.mul_assoc A P Z,
    trace_mul_comm A (P * Z), Matrix.mul_assoc P Z A, sub_self]

/-- A marked trace of the signed resolvent jet is invariant whenever the
mark commutes with both frame generators. A coordinate colour block may
therefore be traced separately under block-diagonal frame rotations. -/
theorem markedTrace_negativeInverseSecond_moving_similarity
    (P C K D E A A' : Matrix ι ι R) (hCK : C * K = 1) (hKC : K * C = 1)
    (hPA : P * A = A * P) (hPA' : P * A' = A' * P) :
    trace (P * negativeInverseSecond C (D + ⁅A, K⁆)
        (E + (⁅A, D⁆ + ⁅A, D⁆) + ⁅A, ⁅A, K⁆⁆ + ⁅A', K⁆)) =
      trace (P * negativeInverseSecond C D E) := by
  rw [negativeInverseSecond_moving_similarity C K D E A A' hCK hKC]
  simp only [Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub,
    trace_weighted_commutator_zero P A _ hPA, trace_weighted_commutator_zero P A' _ hPA',
    add_zero, sub_zero]

end Mettapedia.Analysis.MatrixLogDetJets
