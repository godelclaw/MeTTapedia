import Mettapedia.Combinatorics.WitnessRigidity.GapStar
import Mettapedia.Combinatorics.WitnessRigidity.SkipProgramBudget
import Mettapedia.Combinatorics.WitnessRigidity.GapDirect

/-!
# Paying for orientation errors from part of the exponential margin
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B]
variable {G : I → I → Prop} {x y z : Bits I} {U F : Finset I}
variable {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {side : I → Bool} {t : Bool}
variable {h r e ℓ k g D : ℕ}

structure Margin (n g D k ℓ : ℕ) : Prop where
  positive : 0 < D
  size : n ≤ 2*D*k
  radius : 8*D*g ≤ k
  skip : 10000*g ≤ n
  centers : 1200000*g ≤ ℓ
  orient : 100000*(2*k*48) ≤ ℓ

theorem absorb_error {δ μ C : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ μ) (hd : 0 ≤ δ)
    (hb : δ ^ 3 * ratio^h ≤ 2^(2*k) * ratio^(2*e))
    (hs : 16 * (2 * e) + (960 * r + 2*ℓ) ≤ 16 * h)
    (he : μ ≤ C * (16 / 15)^r * δ) (hp : 100000*(2*k*48) ≤ ℓ) :
    μ ^ 48 * growth ^ ℓ ≤ C ^ 48 := by
  let c := (2:ℝ)^(2*k)
  have hc' : 1 ≤ c := one_le_pow₀ (by norm_num)
  have hpos : 0 < c := zero_lt_one.trans_le hc'
  have hu : (δ/c)^3 * ratio^h ≤ ratio^(2*e) := by
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    refine hb.trans ?_
    rw [mul_comm (ratio^(2*e))]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hc' (by decide)) (pow_nonneg ratio_pos.le _)
  have hv : μ/c ≤ C * (16 / 15)^r * (δ/c) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right he hpos.le
  have hh := absorb hc (div_nonneg hm hpos.le) (div_nonneg hd hpos.le) hu hs hv
  have hf : c^48 ≤ growth^ℓ := by
    unfold c
    rw [← pow_mul]
    exact (SkipProgram.power _).trans (pow_le_pow_right₀ growth_ge hp)
  refine le_trans ?_ hh
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),two_mul ℓ,pow_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hf (mul_nonneg (pow_nonneg hm _) (pow_nonneg growth_pos.le _))

variable [Nonempty I]

theorem Margin.good (s : Margin (Fintype.card I) g D k ℓ)
    (hg : Allows G g d) (hi : Induced G H)
    (hs : ∀ i j, G i j → G j i) (hl : ∀ i, ¬ G i i) (hn : a ≠ c)
    (hP : ∀ x, P x → Good G H d a c r (2*ℓ) x) : SkipMask.Small G P ℓ := by
  have hh := (base_pins hs hl).pos
  have hh' := bulk_pos hh P
  have hf := zero_le_one.trans (factor_ge I)
  unfold SkipMask.Small
  rcases hh'.eq_or_lt with he|he
  · rw [← he,zero_pow (by decide : 48 ≠ 0),zero_mul]
    exact pow_nonneg hf _
  obtain ⟨K,hK,h,e,Q,hb,hc,hd⟩ := choose_profile hh hn hP he
  exact absorb_error hf hh' (bulk_pos hh Q)
    (direct_bulk hg (hi.sub hK) hs hl hn hd s.positive s.size s.radius) hc hb s.orient

theorem Margin.stars (s : Margin (Fintype.card I) g D k ℓ)
    (hg : Allows G g d) (hs : Across G side) (hl : ∀ i j, G i j → G j i) (hn : a ≠ c)
    (hP : ∀ x, P x → StarCase G d a c side t h r e x)
    (hu : loss r e + 2*ℓ ≤ h) : SkipMask.Small G P ℓ := by
  have hp := star_decay hg hs hl hn hP hu s.centers
  have hk := base_pins hl (fun i h => hs _ _ h rfl)
  have he : bulk (base G) P ≤ 1 :=
    (sum_le_sum (s := univ) (fun _ _ => keep_le hk.pos P _)).trans_eq hk.total
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (bulk_pos hk.pos P) he (by decide : 3 ≤ 48))
      (pow_nonneg growth_pos.le _)).trans (hp.trans (one_le_pow₀ (factor_ge I)))

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
