import Mettapedia.Combinatorics.WitnessRigidity.PercentBalance
import Mettapedia.Combinatorics.WitnessRigidity.SpliceUniversal

/-!
# A bound in terms of the squared scores actually observed
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset CrossRead SkipLaw
open scoped Classical

noncomputable section

open PercentRead CrossMass

variable {I : Type*} [Fintype I] {m : Bits I → ℝ} {i j : I} {x y : Bits I}
variable {U V : Bits I → Finset I} {T : I → Bits I → ℝ}

variable {P : Bits I → Prop} {θ b : ℝ} {a : I → Bits I → ℝ}

variable {O : Bits I → Finset I}

def squares (a : I → Bits I → ℝ) (i : I) (x : Bits I) := (a i x)^2

theorem quadratic (hm : Distribution m) (hu : Preserves U) (hp : 0 < bulk m P)
    (hb : ∀ i x, |a i x| ≤ b) (ht : |θ| * b ≤ 1/2)
    (hr : Row m (fun i x => 1 + θ * a i x)) :
    θ * reading m P a U - 2 * θ^2 * reading m P (squares a) U ≤
      -(bulk m P * Real.log (bulk m P)) := by
  let f := fun i x => 1 + θ * a i x
  have hh (i x) := linear_log (u := θ * a i x) (by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hb i x) (abs_nonneg _)).trans ht)
  have he (i x) : θ * a i x - 2 * θ^2 * squares a i x ≤ Real.log (f i x) := by
    unfold f squares
    linarith only [(hh i x).2]
  let g := fun x => θ * (∑ i ∈ U x, a i x) - 2 * θ^2 * (∑ i ∈ U x, squares a i x)
  have hs (x) : g x ≤ Real.log (observedProduct f U x) + 0 := by
    rw [add_zero,observedProduct,Real.log_prod (fun i _ => (hh i x).1.ne')]
    unfold g
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun i _ => he i x
  have hv := conditional_gain hm (fun x => prod_pos (fun i _ => (hh i x).1))
    (hu _ _ hm hr) hs hp
  have hw (x) : keep m P x * g x = θ * (keep m P x * ∑ i ∈ U x, a i x) -
      2 * θ^2 * (keep m P x * ∑ i ∈ U x, squares a i x) := by unfold g; ring
  simpa only [hw,sum_sub_distrib,← mul_sum,zero_sub,mul_neg,reading] using hv

theorem square_mono (hm : Distribution m) (hu : ∀ x, U x ⊆ V x) :
    reading m P (squares a) U ≤ reading m P (squares a) V := by
  apply sum_le_sum
  intro x _
  refine mul_le_mul_of_nonneg_left ?_ (keep_pos hm.pos P x)
  exact sum_le_sum_of_subset_of_nonneg (hu x) fun _ _ _ => sq_nonneg _

theorem square_max (hm : Distribution m) (hb : ∀ i x, |a i x| ≤ b) :
    reading m P (squares a) U ≤ bulk m P * (b^2 * Fintype.card I) := by
  rw [bulk,sum_mul]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (keep_pos hm.pos P x)
  have hh (i) : squares a i x ≤ b^2 := by
    simpa [squares] using pow_le_pow_left₀ (abs_nonneg _) (hb i x) 2
  apply (sum_le_sum (fun i _ => hh i)).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) (sq_nonneg _)

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
