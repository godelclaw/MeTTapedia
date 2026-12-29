import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.PercentPrice

/-!
# Conditioning costs at most the negative log mass of the selected event
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

theorem conditional_gain {X : Type*} [Fintype X] {m g f : X → ℝ} {P : X → Prop} {C : ℝ}
    (hm : Distribution m) (hp : ∀ x, 0 < f x) (ht : ∑ x, m x * f x = 1)
    (hg : ∀ x, g x ≤ Real.log (f x) + C) (hb : 0 < bulk m P) :
    (∑ x, keep m P x * g x) ≤ bulk m P * (C - Real.log (bulk m P)) := by
  let δ := bulk m P
  have he (x) : keep m P x * g x ≤ δ * (m x * f x) +
      keep m P x * (C - Real.log δ - 1) := by
    have hu := Real.log_le_sub_one_of_pos (mul_pos hb (hp x))
    rw [Real.log_mul hb.ne' (hp x).ne'] at hu
    have hv : g x ≤ δ * f x + (C - Real.log δ - 1) := by
      unfold δ
      linarith only [hu,hg x]
    apply (mul_le_mul_of_nonneg_left hv (keep_pos hm.pos P x)).trans
    rw [mul_add,mul_left_comm (keep m P x) δ (f x)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (keep_le hm.pos P x) (hp x).le) hb.le) _
  apply (sum_le_sum (s := univ) (fun x _ => he x)).trans
  rw [sum_add_distrib,← mul_sum,ht,← sum_mul]
  change δ * 1 + δ * (C - Real.log δ - 1) ≤ δ * (C - Real.log δ)
  exact le_of_eq (by ring)

/-- A signed linear tilt. The quadratic remainder works for both signs. -/
theorem linear_log {u : ℝ} (hu : |u| ≤ 1/2) :
    0 < 1 + u ∧ u ≤ Real.log (1 + u) + 2*u^2 := by
  have hh : 1/2 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have hp : 0 < 1 + u := by linarith
  refine ⟨hp,?_⟩
  have hn : u - 2*u^2 ≤ 1 - (1+u)⁻¹ := by
    apply le_of_mul_le_mul_right _ hp
    rw [sub_mul 1,inv_mul_cancel₀ hp.ne']
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg u)]
  linarith only [hn,log_lower hp]

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
