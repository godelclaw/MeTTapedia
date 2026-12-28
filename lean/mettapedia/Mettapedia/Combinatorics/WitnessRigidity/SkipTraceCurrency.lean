import Mettapedia.Combinatorics.WitnessRigidity.SkipTraceSaving

/-!
# Converting all penalties to powers of one common base
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
open Finset CrossMass CrossRead SkipLaw
open scoped Classical

variable {I B : Type*}

noncomputable section

def growth : ℝ := 1 + 1 / 100000

theorem growth_ge : 1 ≤ growth := by norm_num [growth]

theorem growth_pos : 0 < growth := zero_lt_one.trans_le growth_ge

theorem growth_quiet : quietRate * growth ≤ 1 := by norm_num [growth,quietRate]

theorem growth_step : 300 ≤ growth ^ 600000 := by
  have hh : (101:ℝ)/100 ≤ growth ^ 1000 := by
    refine le_trans ?_ (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/100000) 1000)
    norm_num
  rw [show (600000 : ℕ) = 1000 * 600 by decide,pow_mul]
  have hu : (27:ℝ)/10 ≤ (101/100 : ℝ)^100 := by norm_num
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hh 600)
  rw [show (600 : ℕ) = 100 * 6 by decide,pow_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hu 6)
  norm_num

def loss (r e : ℕ) := 1200000 * r + 600000 * e

theorem bill_loss (r e : ℕ) : (bill r e)^2 * 16^e ≤ growth ^ loss r e := by
  have hg : (300:ℝ)^2 ≤ growth ^ 1200000 := by
    rw [show (1200000 : ℕ) = 600000 * 2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) growth_step _
  have hh : 64 ≤ growth ^ 600000 := le_trans (by norm_num) growth_step
  rw [loss,pow_add,pow_mul,pow_mul]
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hg r)
    (pow_le_pow_left₀ (by norm_num) hh e) (by positivity) (pow_nonneg (pow_nonneg growth_pos.le _) _))
  have h₁ : ((300:ℝ)^r)^2 = (300^2 : ℝ)^r := by rw [← pow_mul,Nat.mul_comm,pow_mul]
  have h₂ : ((2:ℝ)^e)^2 = (2^2 : ℝ)^e := by rw [← pow_mul,Nat.mul_comm,pow_mul]
  rw [bill,mul_pow,h₁,h₂,mul_assoc,← mul_pow]
  norm_num

theorem convert_star {δ : ℝ} {h r e ℓ : ℕ}
    (hm : δ ^ 3 * (1/16)^e ≤ (bill r e)^2 * quietRate^h)
    (hs : loss r e + ℓ ≤ h) :
    δ ^ 3 * growth ^ ℓ ≤ 1 := by
  have hq : 0 ≤ quietRate := by norm_num [quietRate]
  have he : δ ^ 3 ≤ growth ^ loss r e * quietRate ^ h := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (bill_loss r e) (pow_nonneg hq _))
    rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < (16:ℝ)^e)] at hm
    exact hm.trans_eq (by ring)
  refine le_trans (mul_le_mul_of_nonneg_right he (pow_nonneg growth_pos.le _)) ?_
  rw [mul_right_comm,← pow_add]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ growth_ge hs) (pow_nonneg hq _)).trans ?_
  rw [← mul_pow,mul_comm]
  exact pow_le_one₀ (mul_nonneg hq growth_pos.le) growth_quiet

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable [Fintype B]
variable [Fintype I]
variable {side : I → Bool} {t : Bool} {O : Bits I → Finset I}
variable {h r e : ℕ}
variable [Nonempty I]

theorem star_decay {ℓ : ℕ} (hg : Correct G d) (hs : Across G side)
    (hl : ∀ i j, G i j → G j i) (hn : a ≠ c)
    (hP : ∀ x, P x → StarCase G d a c side t h r e x)
    (hu : loss r e + ℓ ≤ h) :
    (bulk (base G) P)^3 * growth ^ ℓ ≤ 1 :=
  convert_star (star_bulk hg hs hl hn hP) hu

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
