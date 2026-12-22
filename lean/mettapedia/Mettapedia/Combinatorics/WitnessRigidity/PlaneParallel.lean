import Mettapedia.Combinatorics.WitnessRigidity.FlagFlat

/-!
# Four outputs from two parallel lines

In any set of outputs a scalar observation taking three values, with
two different outputs over a single value, forces a fourth output.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Plane
open Finset Module Peirce Mettapedia.Combinatorics.WitnessRigidity.Flag
open scoped Classical

variable {Y : Type*}

theorem four {A : Finset Y} {p : Y → F} (onto : ∀ a, ∃ y ∈ A, p y = a)
    {x y : Y} (i : x ∈ A) (j : y ∈ A) (n : x ≠ y) (e : p x = p y) :
    4 ≤ #A := by
  have t : univ ⊆ A.image p := fun a _ => mem_image.mpr (onto a)
  have w : ¬Set.InjOn p (A : Set Y) := fun h => n (h i j e)
  have b := card_le_card t
  rw [card_univ,ZMod.card] at b
  exact Nat.succ_le_of_lt (lt_of_le_of_lt b
    (lt_of_le_of_ne card_image_le (mt card_image_iff.mp w)))

variable [AddCommGroup Y] [Module F Y]

theorem parallel {A : Finset Y} {p : Y →ₗ[F] F} {a b v w z : Y}
    (i : ∀ t : F, a + t • v + t^2 • z ∈ A)
    (j : ∀ t : F, b + t • w + t^2 • z ∈ A)
    (s : p z = 0) (n : z ≠ 0) (u : p v = 0) (l : p w ≠ 0) :
    4 ≤ #A := by
  have r : ∀ x, ∃ y ∈ A, p y = x := by
    intro x
    refine ⟨_,j ((x-p b)/p w),?_⟩
    rw [map_add,map_add,map_smul,map_smul,s,smul_zero,add_zero,smul_eq_mul,div_mul_cancel₀ _ l]
    abel
  have t : ∃ k : F, a + k • v + k^2 • z ≠ a := by
    by_contra! h
    have d := h 1
    have e := h (-1)
    rw [one_pow,one_smul,one_smul] at d
    rw [neg_one_smul,neg_one_sq,one_smul] at e
    have q : (2:F) • z = 0 := by
      rw [two_smul]
      linear_combination (norm := abel) d + e
    exact n ((smul_eq_zero.mp q).resolve_left (by decide))
  obtain ⟨k,g⟩ := t
  exact four r (i k) (by simpa using i 0) g (by simp [s,u])

end Mettapedia.Combinatorics.WitnessRigidity.Plane
