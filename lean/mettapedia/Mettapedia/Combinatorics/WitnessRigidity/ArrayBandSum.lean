import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandPrimitive

/-!
# Summing the discrete fees up to the exact cutoff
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


theorem left_sum (hx : 0 ≤ x) (hl : x*l ≤ 1) :
    x*(∑ j ∈ range (l+1), fee (x*j)) ≤
      primitive (x*l) - primitive 0 + x*fee 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hh : x*l ≤ x*((l+1:ℕ):ℝ) := by gcongr; exact Nat.le_succ _
    have ht := primitive_step (by positivity) hh hl
    have hc := ih (hh.trans hl)
    rw [sum_range_succ]
    push_cast at ht ⊢
    linarith

theorem discrete (hx : 0 ≤ x) (hl : x*l ≤ 1) :
    x*(∑ j ∈ range (l+1), fee (x*j)) ≤ area+x := by
  have he := left_sum hx hl
  have hc := primitive_le (by positivity) hl
  have hh : fee 0 ≤ 1 := by
    unfold fee
    rw [add_zero,Real.sqrt_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  linarith [area_eq,mul_le_mul_of_nonneg_left hh hx]

theorem fees_eq (l b u : ℕ) (ρ : ℝ) :
    fees b u l ρ =
      ((∑ j ∈ range l, fee (ρ*b^2*j))*b^2+l*(20*(b:ℝ)+1))*u := by
  unfold fees rent
  simp_rw [add_assoc]
  rw [← sum_mul,sum_add_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul]

theorem cutoff (hx : 0 < x) :
    ∃ l : ℕ, x*l ≤ 1 ∧ 1 ≤ x*((l+1:ℕ):ℝ) := by
  refine ⟨⌊1/x⌋₊,?_,?_⟩
  · rw [mul_comm,← le_div_iff₀ hx]
    exact Nat.floor_le (by positivity)
  rw [mul_comm,← div_le_iff₀ hx]
  push_cast
  exact (Nat.lt_floor_add_one _).le

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
