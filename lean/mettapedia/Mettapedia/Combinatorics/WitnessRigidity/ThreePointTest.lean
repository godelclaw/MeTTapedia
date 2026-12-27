import Mettapedia.Combinatorics.WitnessRigidity.LinearBudgetRows

/-!
# One exchange and one common atom as a threshold test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

def Aligned (x y z : X) :=
  ((x ⊓ y) ≤ z ∨ z ≤ (x ⊓ y)) ∧ ((x ⊔ y) ≤ z ∨ z ≤ (x ⊔ y))

theorem first (x y : X) : Aligned x y x := ⟨.inl inf_le_left,.inr le_sup_left⟩
theorem second (x y : X) : Aligned x y y := ⟨.inl inf_le_right,.inr le_sup_right⟩
theorem bottom (x y : X) : Aligned x y (x ⊓ y) :=
  ⟨.inl le_rfl,.inr (inf_le_left.trans le_sup_left)⟩
theorem top (x y : X) : Aligned x y (x ⊔ y) :=
  ⟨.inl (inf_le_left.trans le_sup_left),.inl le_rfl⟩

theorem aligned (hx : x ≤ z ∨ z ≤ x) (hy : y ≤ z ∨ z ≤ y) : Aligned x y z := by
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact ⟨.inl (inf_le_left.trans hx),.inl (sup_le hx hy)⟩
  · exact ⟨.inl (inf_le_left.trans hx),.inr (hy.trans le_sup_right)⟩
  · exact ⟨.inl (inf_le_right.trans hy),.inr (hx.trans le_sup_left)⟩
  · exact ⟨.inr (le_inf hx hy),.inr (hx.trans le_sup_left)⟩

theorem shared (h : x ≤ z ∨ z ≤ x) (y : X) :
    Aligned x y (z ⊓ y) ∧ Aligned x y (z ⊔ y) := by
  have he : x ⊓ y ≤ z ⊔ y := inf_le_right.trans le_sup_right
  have hf : z ⊓ y ≤ x ⊔ y := inf_le_right.trans le_sup_right
  rcases h with h|h
  · exact ⟨⟨.inl (inf_le_inf h le_rfl),.inr hf⟩,⟨.inl he,.inl (sup_le_sup h le_rfl)⟩⟩
  · exact ⟨⟨.inr (inf_le_inf h le_rfl),.inr hf⟩,⟨.inl he,.inr (sup_le_sup h le_rfl)⟩⟩

/-- Sorting two unit masses, with a third mass already in order
relative to the two outputs, preserves the passing half-line. -/
def Test (f : X → ℝ) :=
  ∀ x y z, Aligned x y z → ∀ t : ℝ, 0 ≤ t →
    f x + f y + t*f z ≤ 0 → f (x ⊓ y) + f (x ⊔ y) + t*f z ≤ 0

def Rises (f : X → ℝ) (x y : X) :=
  f x + f y < f (x ⊓ y) + f (x ⊔ y)

theorem Rises.symm (h : Rises f x y) : Rises f y x := by
  rwa [Rises,inf_comm,sup_comm,add_comm (f y)]

theorem Test.pair (h : Test f) (x y : X) (he : f x + f y ≤ 0) :
    f (x ⊓ y) + f (x ⊔ y) ≤ 0 := by
  simpa using h x y x (first x y) 0 le_rfl (by simpa)

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
