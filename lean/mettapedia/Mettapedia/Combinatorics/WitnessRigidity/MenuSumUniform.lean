import Mettapedia.Combinatorics.WitnessRigidity.MenuSumJoin
import Mettapedia.Combinatorics.WitnessRigidity.PricedControls

/-!
# The menu and rank of one budget shared by every state
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MenuSum
open Finset Priced JointRank
open scoped Classical

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
  {F : Finset (Finset I)}

abbrev Offer (P : Type*) (F : Finset (Finset I)) := Panel (fun _ : I => P) F

def serve [Preorder P] (x : Offer P F) (z : ↥F × P) :=
  ∃ i ∈ x.2.val, i ∈ z.1.val ∧ x.1 i ≤ z.2

def request (F : Finset (Finset I)) (P : Type*) :
    ↥F × P ≃ Panel (fun _ : I => Unit) F × P where
  toFun z := ((fun _ => (),z.1),z.2)
  invFun z := (z.1.2,z.2)
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨w,s⟩,b⟩; simp [show w = (fun _ => ()) from Subsingleton.elim _ _]

omit [Fintype I] [DecidableEq I] [Fintype P] in
theorem serve_iff [Preorder P] (x : Offer P F) (z : ↥F × P) :
    serve x z ↔ feasible (allPass (fun _ : I => P)) (charge (fun _ => id)) F x
      (request F P z) := by
  simp [serve,feasible,allPass,charge,enabled,request,and_assoc]

theorem menu [Preorder P] [Nonempty P] (one : ∀ i, {i} ∈ F) :
    freeWidth (serve (P := P) (F := F)) univ =
      Fintype.card I * width (fun (_ : P) (_ : Unit) => True) (fixed id) univ := by
  have eq (s : Finset (Offer P F)) :
      Private serve (fun _ _ => (0:ℕ)) s ↔
      Private (feasible (allPass (fun _ : I => P)) (charge (fun _ => id)) F)
        (fun _ _ => (0:ℕ)) s := by
    simp only [Private,serve_iff]
    congr! 3
    exact (request F P).exists_congr_left
  unfold freeWidth width
  simp_rw [eq]
  have e := identity (allPass (fun _ : I => P)) (charge (fun _ => id)) one
  change _ = ∑ _ : I, width (fun (_ : P) (_ : Unit) => True) (fixed id) univ at e
  rw [sum_const,card_univ,smul_eq_mul] at e
  exact e

theorem chain [LinearOrder P] [Nonempty P] (one : ∀ i, {i} ∈ F) :
    freeWidth (serve (P := P) (F := F)) univ = Fintype.card I := by
  rw [menu one]
  have h : width (fun (_ : P) (_ : Unit) => True) (fixed id) univ = 1 := by
    apply le_antisymm (all_ones_ordered id)
    obtain ⟨x⟩ := ‹Nonempty P›
    apply le_width_iff.mpr
    exact ⟨{x},subset_univ _,card_singleton _,by simp [Private]⟩
  rw [h,mul_one]

end Mettapedia.Combinatorics.WitnessRigidity.MenuSum
