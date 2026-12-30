import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandSum

/-!
# A bound on total fees independent of the number of bands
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


theorem overhead_real (hb : 21 ≤ (b:ℝ)) (hl : ρ*b^2*l ≤ 1) (hp : 0 ≤ ρ) :
    ρ*((l+1:ℕ):ℝ)*(20*b+1) ≤ 21/b + ρ*b^2 := by
  have hh : 0 < (b:ℝ) := by linarith
  have he : 20*(b:ℝ)+1 ≤ 21*b := by linarith
  calc
    _ ≤ ρ*((l:ℝ)+1)*(21*b) := by push_cast; gcongr
    _ = 21*(ρ*b^2*l)/b + 21*ρ*b := by field_simp
    _ ≤ _ := by
      have hh' := mul_le_mul_of_nonneg_right hb (show 0 ≤ ρ*b by positivity)
      have := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl
        (show (0:ℝ) ≤ 21 by norm_num)) hh.le)
      linarith

theorem total_fees (hb : 21 ≤ b) (hp : 0 ≤ ρ) (hl : ρ*b^2*l ≤ 1) (u : ℕ) :
    ρ*fees b u (l+1) ρ ≤ (area + 21/b + 2*ρ*b^2)*u := by
  have hh := discrete (by positivity) hl
  have he := overhead_real (by exact_mod_cast hb) hl hp
  rw [fees_eq,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
