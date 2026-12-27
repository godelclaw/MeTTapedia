import Mettapedia.Combinatorics.WitnessRigidity.SignFivePolynomial

/-!
# The exact minimum number of matrices for sign on five disjoint triples
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignFive
open Finset SignProduct
open scoped Classical

variable {I : Type*} [Fintype I]

theorem identity : Identity solution := by
  apply identity_iff.mpr
  intro i j k l m
  simp only [Pi.one_apply,one_mul,read,multiplier,ite_true,ite_false,show (1:Fin 5) ≠ 0 by decide,
    show (2:Fin 5) ≠ 0 by decide,show (3:Fin 5) ≠ 0 by decide,show (4:Fin 5) ≠ 0 by decide,
    Pi.smul_apply,smul_eq_mul]
  rw [sum_fourteen]
  exact polynomial (w i) (w j) (w k) (w l) (w m) (sign i) (sign j) (sign k) (sign l) (sign m)

/-- The upper bound has full support. The lower bound allows arbitrary zeros. -/
theorem optimal :
    Identity solution ∧ (∀ m i k, solution m i k ≠ 0) ∧
    (∀ (J : Type) [Fintype J] (A : J → Weights), Identity A → 14 ≤ Fintype.card J) :=
  ⟨identity,nonzero,fun _ _ _ e => e.minimum⟩

theorem no_thirteen (A : Fin 13 → Weights) : ¬ Identity A := by
  intro e
  have cmp := e.minimum
  rw [Fintype.card_fin] at cmp
  omega

end Mettapedia.Combinatorics.WitnessRigidity.SignFive
