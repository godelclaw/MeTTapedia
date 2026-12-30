import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesCapacity

/-!
# Discrete convexity of the reciprocal binomial prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

namespace Circle

variable {s : ℕ}


theorem price_pos (hk : k ≤ m) : 0 < price m k := by
  have hh := Nat.choose_pos (by omega : k-1 ≤ m-1)
  unfold price
  positivity

theorem price_anti (h : k ≤ t) (ht : t ≤ m/2) : price m t ≤ price m k := by
  have hp := Nat.choose_pos (by omega : k-1 ≤ m-1)
  apply one_div_le_one_div_of_le (by exact_mod_cast hp)
  exact_mod_cast choose_mono_left (by omega : k-1 ≤ t-1) (by omega : t-1 ≤ (m-1)/2)

def slope (m k : ℕ) := price m k - price m (k+1)

theorem slope_eq (hk : 0 < k) (hm : k < m) :
    slope m k = price m k * (1 - (k : ℝ) / (m-k : ℕ)) := by
  have h₀ := Nat.choose_pos (by omega : k-1 ≤ m-1)
  have h₁ := Nat.choose_pos (by omega : k ≤ m-1)
  have h₂ : 0 < m-k := by omega
  have hh := Nat.choose_succ_right_eq (m-1) (k-1)
  rw [Nat.sub_add_cancel hk,show m-1-(k-1) = m-k by omega] at hh
  unfold slope
  rw [mul_sub,mul_one]
  congr 1
  unfold price
  rw [Nat.add_sub_cancel]
  field_simp
  exact_mod_cast hh.symm

theorem slope_nonneg (ht : k+1 ≤ m/2) : 0 ≤ slope m k :=
  sub_nonneg.mpr (price_anti (by omega) ht)

theorem slope_anti (hk : 0 < k) (h : k ≤ t) (ht : t+1 ≤ m/2) :
    slope m t ≤ slope m k := by
  rw [slope_eq hk (by omega),slope_eq (by omega : 0 < t) (by omega)]
  apply mul_le_mul (price_anti h (by omega)) _ _ (price_pos (by omega : k ≤ m)).le
  · apply sub_le_sub_left
    exact div_le_div₀ (by positivity) (by exact_mod_cast h)
      (by exact_mod_cast (by omega : 0 < m-t)) (by exact_mod_cast (by omega : m-t ≤ m-k))
  · apply sub_nonneg.mpr
    rw [div_le_one (by exact_mod_cast (by omega : 0 < m-t))]
    exact_mod_cast (by omega : t ≤ m-t)

end Circle

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
