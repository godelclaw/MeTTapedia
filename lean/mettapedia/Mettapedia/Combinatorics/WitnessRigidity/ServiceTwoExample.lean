import Mettapedia.Combinatorics.WitnessRigidity.ServiceMenu

/-!
# Adaptive gain and incompatible capacity optima on two sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
open Finset Service SpliceMasks Isolation
open scoped Classical BigOperators

noncomputable section


theorem W_zero (c : Bool) : W c 0 = if c then 6 else 3 := by cases c <;> rfl
theorem W_one (c : Bool) : W c 1 = if c then 6 else 12 := by cases c <;> rfl
theorem W_two (c : Bool) : W c 2 = if c then 15 else 12 := by cases c <;> rfl

def pair : Rule 2 := forward true (fun z => decide (z = 2))

def fixed (p : Fin 2 → Bool) : Rule 2 := fun _ => p

theorem pair_cost : admissible pair ∧ bill W pair 81 = 162 := by
  refine ⟨(admissible_iff _).mpr (forward_separated _ _),?_⟩
  rw [pair,forward_bill]
  norm_num [branchCost,Fin.sum_univ_three,W_zero,W_one,W_two,
    show (0 : Symbol) ≠ 2 by decide,show (1 : Symbol) ≠ 2 by decide]

theorem fixed_cost (p : Fin 2 → Bool) : admissible (fixed p) ∧
    bill W (fixed p) 81 = if p 0 = p 1 then (if p 0 then 180 else 252) else 198 := by
  have he : fixed p = forward (p 0) (fun _ => p 1) := by
    funext x i
    fin_cases i <;> rfl
  rw [he,forward_bill]
  refine ⟨(admissible_iff _).mpr (forward_separated _ _),?_⟩
  cases h : p 0 <;> cases g : p 1 <;> norm_num [branchCost,Fin.sum_univ_succ,W]

theorem fixed_lower (p : Fin 2 → Bool) : 180 ≤ bill W (fixed p) 81 := by
  rw [(fixed_cost p).2]
  split_ifs <;> norm_num

theorem branch_bound (c : Bool) (f : Symbol → Bool) :
    162 ≤ branchCost W c f 81 ∧
      (branchCost W c f 144 = 0 → branchCost W c f 81 = 252) := by
  simp only [branchCost,Fin.sum_univ_three]
  cases c <;> cases h : f 0 <;> cases g : f 1 <;> cases j : f 2 <;> norm_num [W_zero,W_one,W_two]

theorem pair_optimum {M : Rule 2} (hm : admissible M) :
    162 ≤ bill W M 81 ∧ (bill W M 144 = 0 → bill W M 81 = 252) := by
  obtain ⟨c,f,hf⟩ := two_costs ((admissible_iff _).mp hm) W
  rw [hf,hf]
  exact branch_bound c f

theorem incompatible :
    (∃ M : Rule 2, admissible M ∧ bill W M 144 = 0) ∧
      ¬∃ M : Rule 2, admissible M ∧ bill W M 81 = 162 ∧ bill W M 144 = 0 := by
  constructor
  · refine ⟨forward false (fun _ => false),(admissible_iff _).mpr (forward_separated _ _),?_⟩
    rw [forward_bill]
    norm_num [branchCost,Fin.sum_univ_succ,W]
  rintro ⟨M,hm,h,h'⟩
  exact (by norm_num : (162 : ℚ) ≠ 252) (h.symm.trans ((pair_optimum hm).2 h'))

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
