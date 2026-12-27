import Mettapedia.Combinatorics.WitnessRigidity.CoordinateSpaceClassification
import Mettapedia.Combinatorics.WitnessRigidity.DisjointCosetsFull

/-!
# Factorial equality fills every basis position

The argument counts column bases and works in every characteristic.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharpPairs
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion LaminarMinors AssignmentTrace TightWeights
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {V : Submodule K (J → K)} {j : Fin r → J}

theorem ceiling (j : Fin r → J) (room : Module.finrank K V ≤ r) :
    (Module.finrank K V).factorial * profile V j ≤ r.factorial := by
  let a := Module.finrank K V
  have eq : a.factorial * (r.choose a * (r-a).factorial) = r.factorial := by
    rw [← mul_assoc,mul_comm a.factorial,Nat.choose_mul_factorial_mul_factorial room]
  apply le_trans _ eq.le
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
  exact (card_filter_le _ _).trans_eq (by rw [card_powersetCard,card_univ,Fintype.card_fin])

theorem saturated (room : Module.finrank K V ≤ r)
    (top : (Module.finrank K V).factorial * profile V j = r.factorial)
    (x : Finset (Fin r)) (card : x.card = Module.finrank K V) : IndependentOn V j x := by
  let a := Module.finrank K V
  let t : Finset (Finset (Fin r)) := univ.powersetCard a
  have e : a.factorial * (t.card * (r-a).factorial) = r.factorial := by
    rw [show t = _ from rfl,card_powersetCard,card_univ,Fintype.card_fin,
      ← mul_assoc,mul_comm a.factorial,Nat.choose_mul_factorial_mul_factorial room]
  have same : (t.filter (IndependentOn V j)).card = t.card :=
    Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (r-a))
      (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a) (top.trans e.symm))
  exact Finset.card_filter_eq_iff.mp same x (mem_powersetCard.mpr ⟨subset_univ _,card⟩)

variable [Fintype σ] [Fintype J] {U : σ → Set (Fin r × J)}

theorem exact_at (lam : Laminar U) (rect : Rectangles U) (big : Large (board K U))
    (hit : Attains (board K U) j) : ExactAt (board K U) j ∧
      ∀ x : Finset (Fin r), x.card = WideMinors.count (board K U) →
        IndependentOn (constants (board K U)) j x := by
  have room : WideMinors.count (board K U) ≤ r := by
    obtain ⟨s,T,f,sat⟩ := big.close
    rw [sat.count big f]
    simpa using card_le_univ s
  have inj := distinct (DisjointCosets.live big hit)
  obtain ⟨g,p,gp,eq,n⟩ := hit
  have le := GenericCompletion.bound lam rect big gp inj eq
  have top := le_antisymm (ceiling j room) (n ▸ Nat.mul_le_mul_left _ le)
  exact ⟨⟨g,p,gp,eq,Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) (n.trans top.symm)⟩,
    saturated room top⟩

end Mettapedia.Combinatorics.WitnessRigidity.SharpPairs
