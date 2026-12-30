import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeMinimum

/-!
# A finite relative error bound for recovering all patterns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}


def weak (n u : ℕ) := density n (minimum (Fin n) u) u

theorem allowance {x : ℝ} (hx : 1 ≤ x) (hb : x^2 ≤ m)
    (ht : t = ⌈(m:ℝ)/x⌉₊) : m ≤ t^2 ∧ 4*(t:ℝ) ≤ 8/x*m := by
  subst t
  have hp : 0 < x := by linarith
  have hh : x ≤ (m:ℝ)/x := (le_div_iff₀ hp).mpr (by rwa [← sq])
  have hl := Nat.le_ceil ((m:ℝ)/x)
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/x)
  constructor
  · have hm := (div_le_iff₀ hp).mp hl
    have := hm.trans (mul_le_mul_of_nonneg_left (hh.trans hl) (by positivity))
    rw [← sq] at this
    exact_mod_cast this
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith

theorem relative (hn : 2 ≤ n) (hu : 2 ≤ u) (hx : 1 ≤ ratio n u) :
    weak n u ≤ optimum n u ∧ optimum n u ≤ (1+8/ratio n u)*weak n u := by
  have hf : 2 ≤ Fintype.card (Fin n) := by simpa
  have hb := baseline hf hu
  rw [Fintype.card_fin] at hb
  obtain ⟨hl,hh⟩ := allowance hx hb rfl
  have hk := finite_gap hf hu hl
  unfold weak optimum density
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast upper hf hu) (by positivity)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (b := ((minimum (Fin n) u:ℝ)+4*⌈(minimum (Fin n) u:ℝ)/ratio n u⌉₊))
  · exact_mod_cast hk
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
