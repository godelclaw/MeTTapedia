import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel

/-!
# Signed log-determinant jets under changes of frame

The two terms of the second log-determinant variation may each change under
a moving similarity. Their difference is invariant. The identities use a
two-sided inverse and ordinary trace, and apply to real and complex frames.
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

end Mettapedia.Analysis.MatrixLogDetJets
