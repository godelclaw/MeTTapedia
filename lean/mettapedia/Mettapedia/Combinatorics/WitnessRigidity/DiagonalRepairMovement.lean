import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairRatio

/-!
# Changing the signed coefficient requires mass movement across every layer
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
open Finset JointTest LayerTransport AgreementRepair
open scoped Classical
variable {n : ℕ} {a t : ℝ} {r s : World n → ℝ}
variable {u : ℝ} {p q : World n → ℝ} {m : ℕ}

def movement (r s p q : World n → ℝ) :=
  ∑ z, (|r z - p z| + |s z - q z|)

theorem weight (n : ℕ) (d : ℝ) :
    ∑ z : World n, 2^z.1.val * d = 2 * denom n * d := by
  have he (z : World n) : 2^z.1.val * d = ramp n false d z + ramp n true d z := by
    rcases z with ⟨l,b,x⟩
    cases b <;> simp [ramp]
  simp_rw [he,sum_add_distrib,ramp_sum]
  ring

theorem movement_lower (h : Shape r s t) (k : Shape p q u) :
    2 * denom n * |t-u| ≤ movement r s p q := by
  rw [← weight,movement]
  refine sum_le_sum fun z _ => ?_
  rcases z with ⟨l,b,x⟩
  have he : |change r s l b x - change p q l b x| = 2^l.val * |t-u| := by
    rw [h l b x,k l b x,← abs_of_nonneg (show (0:ℝ) ≤ 2^l.val by positivity),
      ← abs_mul,mul_sub]
    cases b <;> simp [add_comm,← sub_eq_add_neg,abs_sub_comm]
  change 2^l.val * |t-u| ≤ _
  rw [← he]
  unfold change
  rw [show r (l,b,x) - s (l,b,x) - (p (l,b,x) - q (l,b,x)) =
    (r (l,b,x)-p (l,b,x)) - (s (l,b,x)-q (l,b,x)) by ring]
  exact abs_sub _ _

theorem on_segment (n : ℕ) (t u : ℝ) :
    movement (keep n false t) (keep n true t) (keep n false u) (keep n true u) =
      2 * denom n * |t-u| := by
  rw [movement,← weight]
  apply sum_congr rfl
  rintro ⟨l,b,x⟩ _
  by_cases hl : l = 0
  · subst l
    cases b <;> simp [low_keep,abs_sub_comm]
  have he : |(2:ℝ)^l.val * t - 2^l.val * u| = 2^l.val * |t-u| := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2^l.val by positivity)]
  cases b <;> simp [top_keep _ _ hl,he]

end Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
