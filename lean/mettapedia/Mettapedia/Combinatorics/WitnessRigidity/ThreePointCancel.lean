import Mettapedia.Combinatorics.WitnessRigidity.ThreePointDistribute

/-!
# Recovering point distinctions forces the distributive law
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

def Cancels (X : Type*) [Lattice X] :=
  ∀ a b c : X, a ⊓ c = b ⊓ c → a ⊔ c = b ⊔ c → a = b

theorem Cancels.dual (h : Cancels X) : Cancels Xᵒᵈ :=
  fun _ _ _ hl hu => h _ _ _ hu hl

theorem Cancels.shift (h : Cancels X) (hx : x ≤ z) (y : X) :
    x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z := by
  apply h _ _ y
  · have hl : x ⊔ (y ⊓ z) ≤ z := sup_le hx inf_le_right
    calc
      _ = y ⊓ z := le_antisymm (le_inf inf_le_right (inf_le_left.trans hl))
        (le_inf le_sup_right inf_le_left)
      _ = _ := le_antisymm
        (le_inf (le_inf (inf_le_left.trans le_sup_right) inf_le_right) inf_le_left)
        (le_inf inf_le_right (inf_le_left.trans inf_le_right))
  · calc
      _ = x ⊔ y := le_antisymm
        (sup_le (sup_le le_sup_left (inf_le_left.trans le_sup_right)) le_sup_right)
        (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      _ = _ := le_antisymm
        (sup_le ((le_inf le_sup_left hx).trans le_sup_left) le_sup_right)
        (sup_le inf_le_left le_sup_right)

def low (x y z : X) := ((x ⊓ y) ⊔ (x ⊓ z)) ⊔ (y ⊓ z)
def high (x y z : X) := ((x ⊔ y) ⊓ (x ⊔ z)) ⊓ (y ⊔ z)

theorem low_high (x y z : X) : low x y z ≤ high x y z := by
  unfold low high
  exact sup_le (sup_le
    (le_inf (le_inf (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_left))
      (inf_le_right.trans le_sup_left))
    (le_inf (le_inf (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_left))
      (inf_le_right.trans le_sup_right)))
    (le_inf (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right))
      (inf_le_left.trans le_sup_left))

theorem Cancels.wings (h : Cancels X) (x y z : X) :
    (low x y z ⊔ x) ⊓ (low x y z ⊔ y) = low x y z := by
  have hx : low x y z ⊔ x = (y ⊓ z) ⊔ x := by
    unfold low
    rw [sup_right_comm, sup_eq_right.mpr (show (x ⊓ y) ⊔ (x ⊓ z) ≤ x from sup_le inf_le_left inf_le_left),sup_comm]
  have hy : low x y z ⊔ y = (x ⊓ z) ⊔ y := by
    unfold low
    rw [sup_assoc,sup_eq_right.mpr (show y ⊓ z ≤ y from inf_le_left),sup_right_comm,
      sup_eq_right.mpr (show x ⊓ y ≤ y from inf_le_right),sup_comm]
  rw [hx,hy,← h.shift (inf_le_left.trans le_sup_right),inf_comm x,
    ← h.shift inf_le_left,inf_comm y x]
  unfold low
  ac_rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
