import Mettapedia.Combinatorics.WitnessRigidity.JointTestMarginals

/-!
# A family with half its mass on one atom

The corner mass of a coupling equals the sum over its entire interior.
Conversely any admissible interior extends to a plan.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

namespace Half
variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable {π : Option X × Option Y → ℝ}

def atom (X : Type*) [Fintype X] : ℝ := 1 / (2 * Fintype.card X : ℝ)

def half (X : Type*) [Fintype X] : Option X → ℝ
  | none => 1/2
  | some _ => atom X

theorem atom_pos (X : Type*) [Fintype X] [Nonempty X] : 0 < atom X := by
  have hx : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold atom
  positivity

theorem sum_atom (X : Type*) [Fintype X] [Nonempty X] :
    ∑ _ : X, atom X = 1 / 2 := by
  simp [atom]

theorem half_law (X : Type*) [Fintype X] [Nonempty X] : Law (half X) := by
  constructor
  · rintro (_|i)
    · norm_num [half]
    exact (atom_pos X).le
  · rw [Fintype.sum_option]
    simp only [half,sum_atom]
    norm_num

omit [Nonempty X] in
theorem corner (h : Joint (half X) (half Y) π) :
    π (none,none) = ∑ z : X × Y, π (some z.1,some z.2) := by
  have hc := h.row none
  rw [Fintype.sum_option] at hc
  change _ + _ = 1/2 at hc
  have he (y : Y) := h.col (some y)
  simp only [Fintype.sum_option, half] at he
  have hs := sum_congr (s₁ := univ) rfl (fun y _ => he y)
  rw [sum_add_distrib,sum_atom] at hs
  rw [Fintype.sum_prod_type, sum_comm]
  linarith

def fill (a : X × Y → ℝ) : Option X × Option Y → ℝ
  | (none,none) => ∑ z, a z
  | (some x,none) => atom X - ∑ y, a (x,y)
  | (none,some y) => atom Y - ∑ x, a (x,y)
  | (some x,some y) => a (x,y)

theorem fill_joint {a : X × Y → ℝ} (hn : ∀ z, 0 ≤ a z)
    (hr : ∀ x, ∑ y, a (x,y) ≤ atom X) (hc : ∀ y, ∑ x, a (x,y) ≤ atom Y) :
    Joint (half X) (half Y) (fill a) := by
  constructor
  · rintro ⟨_|x,_|y⟩
    · exact sum_nonneg fun z _ => hn z
    · exact sub_nonneg.mpr (hc y)
    · exact sub_nonneg.mpr (hr x)
    exact hn _
  · rintro (_|x) <;> rw [Fintype.sum_option]
    · simp only [fill,half,sum_sub_distrib,sum_atom,Fintype.sum_prod_type]
      rw [sum_comm]
      ring
    simp [fill,half]
  · rintro (_|y) <;> rw [Fintype.sum_option]
    · simp only [fill,half,sum_sub_distrib,sum_atom,Fintype.sum_prod_type]
      ring
    simp [fill,half]

end Half

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
