import Mettapedia.Combinatorics.WitnessRigidity.ThreePointTwo

/-!
# Sharp atom count and strict separation from numerical minimization
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

/-- A fixed budget with a genuine three-point obstruction. -/
def loss (x : Bool × Bool) : ℝ := if x = (false,false) then 1 else -1

theorem two_only : OnTwo marginals loss := by
  apply (two_iff margins_modular margins_determine).mpr
  intro x y a b ha hb he
  rcases x with ⟨_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_⟩ <;>
    norm_num [loss,Prod.inf_def,Prod.sup_def] at he ⊢ <;> linarith

theorem third : ¬ Preserved marginals loss := by
  rw [iff_test margins_modular margins_determine]
  intro h
  have hh := h (false,true) (true,false) _ (bottom _ _) 1 zero_le_one
  norm_num [loss,Prod.inf_def,Prod.sup_def] at hh

/-- All fixed-zero-threshold comparisons pass for this signed loss. -/
def gap (x : Bool × Fin 3) : ℤ :=
  if x.1 then (if x.2 = 0 then 1 else if x.2 = 1 then -1 else 0) else -1

theorem gap_check :
    ∀ x y, gap x + gap y < gap (x ⊓ y) + gap (x ⊔ y) →
      gap x + gap y < 0 ∧ ∀ z, (((x ⊓ y) ≤ z ∨ z ≤ (x ⊓ y)) ∧
        ((x ⊔ y) ≤ z ∨ z ≤ (x ⊔ y))) → gap z ≤ 0 := by
  decide

theorem strict :
    Preserved marginals (fun x => (gap x : ℝ)) ∧
    Rises (fun x => (gap x : ℝ)) (false,2) (true,1) ∧
    0 < gap (true,0) ∧ gap (true,1) < 0 := by
  refine ⟨(iff_test margins_modular margins_determine).mpr (finite_test.mpr ?_),?_,by decide,by decide⟩
  · intro x y hr
    simp only [Rises] at hr
    obtain ⟨ha,hb⟩ := gap_check x y (by exact_mod_cast hr)
    right
    exact ⟨by simp only; exact_mod_cast ha,fun z hz => by simp only; exact_mod_cast hb z hz⟩
  · simp only [Rises]
    exact_mod_cast (show gap (false,2) + gap (true,1) <
      gap ((false,2) ⊓ (true,1)) + gap ((false,2) ⊔ (true,1)) by decide)

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
