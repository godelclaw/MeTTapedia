import Mettapedia.Combinatorics.WitnessRigidity.ThreePointCancel

/-!
# The median interval collapses under cancellation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

def middle (a b x : X) := (a ⊔ x) ⊓ b

theorem Cancels.middle_form (h : Cancels X) (x y z a : X) :
    middle (low x y z) (high x y z) a = low x y z ⊔ (high x y z ⊓ a) := by
  rw [middle,← h.shift (low_high x y z),inf_comm a]

theorem Cancels.ends (h : Cancels X) (x y z : X) :
    let M := middle (low x y z) (high x y z)
    M x ⊓ M y = low x y z ∧ M x ⊔ M y = high x y z := by
  constructor
  · have hh :
        ((low x y z ⊔ x) ⊓ (high x y z)) ⊓ ((low x y z ⊔ y) ⊓ high x y z)
          = ((low x y z ⊔ x) ⊓ (low x y z ⊔ y)) ⊓ (high x y z ⊓ high x y z) := by
      ac_rfl
    rw [h.wings,inf_idem,inf_eq_left.mpr (low_high x y z)] at hh
    exact hh
  · have he : (high x y z ⊓ x) ⊔ (high x y z ⊓ y) = high x y z :=
      h.dual.wings x y z
    rw [h.middle_form,h.middle_form]
    rw [show (low x y z ⊔ (high x y z ⊓ x)) ⊔ (low x y z ⊔ (high x y z ⊓ y)) =
        (low x y z ⊔ low x y z) ⊔ ((high x y z ⊓ x) ⊔ (high x y z ⊓ y)) by ac_rfl]
    rw [he,sup_idem,sup_eq_right.mpr (low_high x y z)]

theorem Cancels.median (h : Cancels X) (x y z : X) : low x y z = high x y z := by
  let M := middle (low x y z) (high x y z)
  have ex := h.ends x z y
  have ey := h.ends y z x
  have h₀ : low x z y = low x y z := by unfold low;ac_rfl
  have h₁ : low y z x = low x y z := by unfold low;ac_rfl
  have h₂ : high x z y = high x y z := by unfold high;ac_rfl
  have h₃ : high y z x = high x y z := by unfold high;ac_rfl
  dsimp only at ex ey
  rw [h₀,h₂] at ex
  rw [h₁,h₃] at ey
  have hh : M x = M y := h _ _ (M z) (ex.1.trans ey.1.symm) (ex.2.trans ey.2.symm)
  obtain ⟨hl,hu⟩ : M x ⊓ M y = low x y z ∧ M x ⊔ M y = high x y z := h.ends x y z
  rw [← hl,← hu,hh,inf_idem,sup_idem]

theorem Cancels.distributes (h : Cancels X) : Distributes X := by
  intro x y z
  have hh : x ⊓ (y ⊔ z) ≤ high x y z := le_inf
    (le_inf (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_left)) inf_le_right
  rw [← h.median,low] at hh
  have he := le_inf hh (show x ⊓ (y ⊔ z) ≤ x from inf_le_left)
  rw [← h.shift (show (x ⊓ y) ⊔ (x ⊓ z) ≤ x from sup_le inf_le_left inf_le_left)] at he
  exact he.trans (sup_le le_rfl ((le_inf inf_le_right
    (inf_le_left.trans inf_le_left)).trans le_sup_left))

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
