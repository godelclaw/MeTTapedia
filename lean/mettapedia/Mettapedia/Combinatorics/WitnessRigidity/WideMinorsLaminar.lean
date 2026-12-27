import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsBound
import Mettapedia.Combinatorics.WitnessRigidity.LaminarMinorsRectangles

/-!
# Reduced minors of laminar rectangles in arbitrary codimension

The column set can be any finite type. The count of constant rows is
intrinsic to the original matrix over the polynomial fraction field.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WideMinors
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S I J : Type*}

open PrimitiveRows

open LaminarMinors

variable [Field K] [Fintype σ] [Fintype J] {U : σ → Set (Fin r × J)}
  {g : Poly σ K} {p : (Fin r → J) → Poly σ K}

theorem factorial (lam : Laminar U) (rect : Rectangles U) (big : Large (board K U))
    (gp : Content (minors (board K U)) g) (eq : ∀ i, minors (board K U) i = g * p i)
    (j : Fin r → J) :
    (count (board K U)).factorial * (p j).support.card ≤ r.factorial :=
  support_bound big (board_terms K U) (lam.forest.chart K)
    (rect.directions K) (lam.transfer K) gp eq j

theorem reduced_exists (lam : Laminar U) (rect : Rectangles U) (big : Large (board K U)) :
    ∃ (g : Poly σ K) (p : (Fin r → J) → Poly σ K),
      Content (minors (board K U)) g ∧ Primitive p ∧
      (∀ i, minors (board K U) i = g * p i) ∧
      ∀ j, (count (board K U)).factorial * (p j).support.card ≤ r.factorial := by
  obtain ⟨d,hd⟩ := exists_content (minors (board K U))
  obtain ⟨q,eq,prim⟩ := hd.reduced big
  exact ⟨d,q,hd,prim,eq,factorial lam rect big hd eq⟩

end Mettapedia.Combinatorics.WitnessRigidity.WideMinors
