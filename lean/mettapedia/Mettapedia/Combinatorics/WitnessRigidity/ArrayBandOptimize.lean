import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandEstimate

/-!
# Optimizing the coefficient by completing the square
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}

variable {f : I → ℕ} {P : Finset ℕ}

variable {D : Finset (Fin b × Fin b)} {z : I → Fin b × Fin b}

open Real

variable {x y δ α β ε ρ κ : ℝ}


def slope := √(1/4 + area)

def bound := 2*slope

theorem area_pos : 0 < area := by
  unfold area
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]

theorem slope_sq : slope^2 = 1/4+area :=
  Real.sq_sqrt (by linarith [area_pos])

theorem scale : 1/2 < slope ∧ bound < 11/10 := by
  have hh : 0 ≤ slope := Real.sqrt_nonneg _
  have hs := slope_sq
  constructor
  · nlinarith [area_pos]
  unfold bound
  unfold area at hs
  have he : √(2:ℝ) < 141422/100000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith

theorem optimum (hx : x ≤ y) (hs : ρ*y = slope) (hp : 0 < ρ)
    (hb : 0 < b) :
    (1+4/b)*x+ρ*(y^2-x^2)+(area+21/b)/ρ ≤ (bound+46/b)*y := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have ht : 21/(b:ℝ) ≤ 42/b*slope := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [scale.1]) hb'.le
  have hg := mul_le_mul_of_nonneg_left hx (show 0 ≤ 4/(b:ℝ) by positivity)
  have he : ρ^2*y^2 = 1/4+area := by rw [← mul_pow,hs,slope_sq]
  have hl : ρ*(2*slope*y) = 2*(1/4+area) := by
    rw [show ρ*(2*slope*y) = 2*slope*(ρ*y) by ring,hs, mul_assoc,← sq,slope_sq]
  rw [← hs] at ht
  unfold bound
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_div_cancel₀ _ hp.ne',show (46:ℝ)/b=4/b+42/b by ring]
  linarith [sq_nonneg (ρ*x-1/2),mul_le_mul_of_nonneg_left hg hp.le]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
