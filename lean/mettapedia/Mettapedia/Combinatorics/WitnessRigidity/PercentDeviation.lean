import Mettapedia.Combinatorics.WitnessRigidity.PercentEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.PercentObservation

/-!
# A deviation estimate for stable observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {m : Bits I → ℝ} {i j : I} {x y : Bits I}
variable {U V : Bits I → Finset I} {T : I → Bits I → ℝ}

variable {P : Bits I → Prop} {θ b : ℝ} {a : I → Bits I → ℝ}

def reading (m : Bits I → ℝ) (P : Bits I → Prop) (a : I → Bits I → ℝ)
    (U : Bits I → Finset I) := ∑ x, keep m P x * ∑ i ∈ U x, a i x

/-- Bounded local scores give an event-conditioned estimate. The event
itself need not be observable from the chosen coordinates. -/
theorem deviation (hm : Distribution m) (hu : Stable U) (hp : 0 < bulk m P)
    (hb : ∀ i x, |a i x| ≤ b) (ht : |θ| * b ≤ 1/2)
    (hr : Row m (fun i x => 1 + θ * a i x)) :
    θ * reading m P a U ≤
      bulk m P * (2 * b^2 * θ^2 * Fintype.card I - Real.log (bulk m P)) := by
  let f := fun i x => 1 + θ * a i x
  have hh (i x) := linear_log (u := θ * a i x) (by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hb i x) (abs_nonneg _)).trans ht)
  have he (i x) : θ * a i x ≤ Real.log (f i x) + 2 * b^2 * θ^2 := by
    refine (hh i x).2.trans ?_
    have hi := pow_le_pow_left₀ (abs_nonneg _) (hb i x) 2
    rw [sq_abs] at hi
    unfold f
    linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg θ)]
  have hs (x) : θ * ∑ i ∈ U x, a i x ≤
      Real.log (observedProduct f U x) + 2 * b^2 * θ^2 * Fintype.card I := by
    have hu' := sum_le_sum (s := U x) (fun i _ => he i x)
    rw [sum_add_distrib,← mul_sum,← Real.log_prod (fun i _ => (hh i x).1.ne'),
      sum_const,nsmul_eq_mul,mul_comm ((U x).card : ℝ)] at hu'
    exact hu'.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_univ _)) (by positivity)) _)
  rw [reading,mul_sum]
  simp_rw [mul_left_comm θ (keep m P _)]
  exact conditional_gain hm
    (fun x => prod_pos (fun i _ => (hh i x).1)) (hr.observed hm hu) hs hp

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
