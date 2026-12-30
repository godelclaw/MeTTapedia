import Mettapedia.QuantumTheory.YangMills.RepairPrediction
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarFrames

/-!
# Error of a finite transported curvature comparison

Expand each product of finite stencils into individual reads. The
curved term follows the ordered transport of that read. In the flat
comparison the same coefficient multiplies its additive value. A
summable bound on the absolute coefficients suffices. No operator
norm proportional to the number of sites is used.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion RealInnerProductSpace Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme.Action

open CenteredTileBound
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion quaternion_one norm_quaternion imaginary norm_imaginary)
open SU2WilsonAveragedHaarFrames (adjointEquiv imaginary_adjointEquiv)
open SU2WilsonAveragedKernel (frame_apply)

variable {a b : Color} {D K t : ℝ} {I J : Type*}

theorem rotation (g : SU2) (a : Color) : ‖adjointEquiv g a - a‖ ≤ 2 * gap g 1 * ‖a‖ := by
  rw [← norm_imaginary, map_sub, imaginary_adjointEquiv, frame_apply]
  have he : quaternion g * imaginary a * quaternion g⁻¹ - imaginary a =
      (quaternion g - 1) * imaginary a * quaternion g⁻¹ +
      imaginary a * (quaternion g⁻¹ - 1) := by noncomm_ring
  rw [he]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  have hg := SU2CenteredBlock.CellGauge.gap_inv g
  simp only [gap,quaternion_one] at hg ⊢
  rw [norm_mul,norm_mul,norm_mul,norm_quaternion,norm_imaginary,hg]
  ring

theorem Sample.transported (h : Sample D a b) {g : SU2} (hg : gap g 1 ≤ D) :
    ‖adjointEquiv g a - b‖ ≤ 5*D^2 := by
  have hd := (show 0 ≤ gap g 1 from norm_nonneg _).trans hg
  have hh := (rotation g a).trans (mul_le_mul (mul_le_mul_of_nonneg_left hg
    (by norm_num : (0:ℝ) ≤ 2)) h.size (norm_nonneg _) (by positivity))
  apply (norm_sub_le_norm_sub_add_norm_sub _ a _).trans
  linarith only [hh,h.error]

def curved (S : Finset I) (w : I → ℝ) (g : I → SU2) (u : I → Color) :=
  ∑ i ∈ S, w i • adjointEquiv (g i) (u i)

def bare (S : Finset I) (w : I → ℝ) (u : I → Color) := ∑ i ∈ S, w i • u i

theorem shift (S : Finset I) (w : I → ℝ) (g : I → SU2) (u v : I → Color)
    (hw : ∑ i ∈ S, |w i| ≤ K) {d ε : ℝ} (hd : 0 ≤ d)
    (hu : ∀ i ∈ S, ‖adjointEquiv (g i) (u i) - v i‖ ≤ d)
    (hf : ‖bare S w v‖ ≤ ε) : ‖curved S w g u‖ ≤ K*d + ε := by
  apply (norm_le_norm_sub_add _ (bare S w v)).trans
  refine add_le_add ?_ hf
  unfold curved bare
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hw hd)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hu i hi) (abs_nonneg _)

/-- The signed sum keeps the output subtraction inside the same
linear combination. A single term of weight minus one suffices for
a direct subtraction. -/
theorem mismatch (S : Finset I) (w : I → ℝ) (g : I → SU2) (u v : I → Color)
    (hw : ∑ i ∈ S, |w i| ≤ K) (hg : ∀ i ∈ S, gap (g i) 1 ≤ D)
    (hu : ∀ i ∈ S, Sample D (u i) (v i))
    (hf : ‖bare S w v‖ ≤ K*t^2) :
    ‖curved S w g u‖ ≤ K * (5*D^2) + K*t^2 :=
  shift S w g u v hw (by positivity) (fun i hi => (hu i hi).transported (hg i hi)) hf

theorem gram (ht : 0 ≤ t) (S : Finset I) (w : I → ℝ) (g : I → SU2) (v : I → Color)
    (hd : 0 ≤ D) (hw : ∑ i ∈ S, |w i| ≤ K) (hg : ∀ i ∈ S, gap (g i) 1 ≤ D)
    (hu : ∀ i ∈ S, ‖v i‖ ≤ K*t)
    (hf : ‖bare S w v‖ ≤ K*t^2) :
    ‖curved S w g v‖ ≤ K * (2*D*(K*t)) + K*t^2 := by
  refine shift S w g v v hw ?_ (fun i hi => (rotation _ _).trans ?_) hf
  · have hk := (sum_nonneg (fun _ _ => abs_nonneg _)).trans hw
    positivity
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (hg i hi) (by norm_num))
      (hu i hi) (norm_nonneg _) (by positivity)

/-- The factor 1/2 is on the Gram correction. Both flat residuals
can be nonzero, at most K t², to accommodate finite cuts. -/
theorem row (ht : 0 ≤ t) (hd : 0 ≤ D) (h : Color) (hh : ‖h‖ ≤ K*t)
    (S : Finset I) (w : I → ℝ) (g : I → SU2) (u v : I → Color)
    (T : Finset J) (z : J → ℝ) (f : J → SU2) (b : J → Color)
    (hw : ∑ i ∈ S, |w i| ≤ K) (hg : ∀ i ∈ S, gap (g i) 1 ≤ D)
    (hu : ∀ i ∈ S, Sample D (u i) (v i))
    (hf : ‖bare S w v‖ ≤ K*t^2)
    (hz : ∑ i ∈ T, |z i| ≤ K) (ha : ∀ i ∈ T, gap (f i) 1 ≤ D)
    (hb : ∀ i ∈ T, ‖b i‖ ≤ K*t)
    (hl : ‖bare T z b‖ ≤ K*t^2) :
    |⟪h,curved S w g u⟫| + |⟪h,curved T z f b⟫|/2 ≤
      (5*K^2 + K^3/2) * (t^3 + t*D^2) := by
  have hk := (sum_nonneg (fun _ _ => abs_nonneg _)).trans hw
  have hr := (abs_real_inner_le_norm h _).trans
    (mul_le_mul hh (mismatch S w g u v hw hg hu hf) (norm_nonneg _) (by positivity))
  have hg' := (abs_real_inner_le_norm h _).trans
    (mul_le_mul hh (gram ht T z f b hd hz ha hb hl) (norm_nonneg _) (by positivity))
  linarith only [hr,hg',mul_nonneg (show 0 ≤ K^3*t by positivity) (sq_nonneg (D-t)),
    show 0 ≤ K^2*t^3 by positivity]

theorem stencil {B X : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ K) (hx : 0 ≤ X)
    (hs : D^2 ≤ B * (t^2 + X)) :
    (5*K^2 + K^3/2) * (t^3 + t*D^2) ≤
      (5*K^2 + K^3/2) * (1+B) * (t^3 + t*X) := by
  rw [mul_assoc (5*K^2 + K^3/2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hs ht, mul_nonneg ht hx]

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme.Action
