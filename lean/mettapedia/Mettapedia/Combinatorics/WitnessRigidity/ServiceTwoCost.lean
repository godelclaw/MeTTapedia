import Mettapedia.Combinatorics.WitnessRigidity.ServiceTwoSites

/-!
# Exact evaluation and optimization of separated two-site choices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset SpliceMasks
open scoped Classical BigOperators

noncomputable section


variable {Z C : Type*} {M : (Fin 2 → Z) → Fin 2 → C}

variable [Fintype Z] {n : ℕ}

def bill (w : C → Z → ℚ) (M : (Fin n → Z) → Fin n → C) (k : ℚ) :=
  excess (picked M (fun _ => w)) k

def branchCost (w : C → Z → ℚ) (c : C) (f : Z → C) (k : ℚ) :=
  ∑ x, ∑ y, max (w c x * w (f x) y - k) 0

theorem forward_bill (w : C → Z → ℚ) (c : C) (f : Z → C) (k : ℚ) :
    bill w (forward c f) k = branchCost w c f k := by
  unfold bill excess branchCost
  rw [← Equiv.sum_comp (finTwoArrowEquiv Z).symm,Fintype.sum_prod_type]
  simp [picked,Fin.prod_univ_two,forward]

theorem backward_bill (w : C → Z → ℚ) (c : C) (f : Z → C) (k : ℚ) :
    bill w (backward c f) k = branchCost w c f k := by
  unfold bill excess branchCost
  rw [← Equiv.sum_comp (finTwoArrowEquiv Z).symm,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp [picked,Fin.prod_univ_two,backward,mul_comm]

theorem two_costs [Nonempty Z] (h : Separated M) (w : C → Z → ℚ) :
    ∃ c f, ∀ k, bill w M k = branchCost w c f k := by
  obtain ⟨c,f,he⟩ := two_cases h
  rcases he with rfl|rfl
  · exact ⟨c,f,forward_bill w c f⟩
  exact ⟨c,f,backward_bill w c f⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
