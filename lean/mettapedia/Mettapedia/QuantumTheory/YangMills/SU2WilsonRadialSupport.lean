import Mettapedia.QuantumTheory.YangMills.SU2WilsonCouplingOrder

/-!
# A supporting plane in squared radius for the Haar log normalizer

The radial susceptibility is no larger than the transverse one. The
Ward equation gives this comparison after multiplication by the third
power of the radius. The resulting tangent bound uses the exact
normalizer, including when a displaced center becomes zero.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonRadialSupport

open SU2WilsonAveragedHessian SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedThermalResponse (radial_ward radialMean_nonneg)
open SU2WilsonAveragedKernel (Z)
open SU2WilsonAveragedClassical (Z_eq_radial)

private lemma response (t : ℝ) :
    HasDerivAt (fun x => radialMean x 1) (radialVariance t) t := by
  have he : (fun x => radialMean x 1) = radialMean 1 :=
    funext fun x => by rw [radialMean_scale 1 x, one_mul]
  rw [he]
  simpa only [one_mul] using hasDerivAt_radialMean_variance 1 t

private lemma ward_eq (t : ℝ) :
    t * radialVariance t = t * (1-(radialMean t 1)^2) - 3*radialMean t 1 := by
  have hw := radial_ward t
  have hz := (radialZ_pos t 1).ne'
  unfold radialVariance radialMean
  field_simp
  linear_combination -(radialZ t 1) * hw

private def imbalance (t : ℝ) :=
  t^3 * (t * (1-(radialMean t 1)^2) - 4*radialMean t 1)

private lemma imbalance_deriv (t : ℝ) :
    HasDerivAt imbalance (-(2 * t^4 * radialMean t 1 * radialVariance t)) t := by
  convert! ((hasDerivAt_id' t).pow 3).mul (((hasDerivAt_id' t).mul
    (((response t).pow 2).const_sub 1)).sub ((response t).const_mul 4)) using 1
  norm_num
  linear_combination 4*t^2 * ward_eq t

theorem susceptibility {t : ℝ} (ht : 0 ≤ t) :
    t * radialVariance t ≤ radialMean t 1 := by
  have hm : AntitoneOn imbalance (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun z _ => (imbalance_deriv z).continuousAt.continuousWithinAt)
      (fun z _ => (imbalance_deriv z).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    rw [(imbalance_deriv z).deriv]
    have h : 0 ≤ z := interior_subset hz
    have h1 := radialMean_nonneg h (by norm_num : (0:ℝ) ≤ 1)
    have := radialVariance_nonneg z
    apply neg_nonpos.mpr
    positivity
  rcases ht.eq_or_lt with he|h
  · rw [← he,zero_mul]; exact radialMean_nonneg le_rfl (by norm_num)
  have hc := hm (Set.mem_Ici.mpr le_rfl) ht ht
  rw [imbalance,imbalance] at hc
  norm_num at hc
  have hh := nonpos_of_mul_nonpos_right hc (by positivity : 0 < t^3)
  linarith only [hh,ward_eq t]

variable {s : ℝ}

theorem ratio (hs : 0 ≤ s) : AntitoneOn (fun x => radialMean s x / x) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) := (hasDerivAt_radialMean_variance s x).div
    (hasDerivAt_id' x) hx.ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
  intro z hz
  have h : 0 < z := interior_subset hz
  change deriv (radialMean s / fun x => x) z ≤ 0
  rw [(hd z h).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hc := susceptibility (mul_nonneg hs h.le)
  rw [← radialMean_scale] at hc
  linarith

/-- A tangent at positive reference radius, evaluated at any other
nonnegative radius. -/
theorem radial (hs : 0 ≤ s) {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    Real.log (radialZ s x) - Real.log (radialZ s r) ≤
      s * radialMean s r / (2*r) * (x^2-r^2) := by
  let c := s * radialMean s r / (2*r)
  let f (z : ℝ) := Real.log (radialZ s z) - c*z^2
  have hd (z : ℝ) : HasDerivAt f (s * radialMean s z - c*(2*z)) z := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using!
      (hasDerivAt_log_radialZ s z).sub (((hasDerivAt_id' z).pow 2).const_mul c)
  have he (z : ℝ) (hz : 0 < z) :
      deriv f z = s*z * (radialMean s z / z - radialMean s r / r) := by
    rw [(hd z).deriv]
    dsimp [c]
    field_simp
  have hu : f x ≤ f r := by
    rcases le_total x r with h|h
    · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        (fun z _ => (hd z).continuousAt.continuousWithinAt)
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt) ?_
        (show x ∈ Icc 0 r from ⟨hx,h⟩) (right_mem_Icc.mpr hr.le) h
      intro z hz
      rw [interior_Icc] at hz
      have hh := ratio hs (mem_Ioi.mpr hz.1) (mem_Ioi.mpr hr) hz.2.le
      rw [he z hz.1]
      exact mul_nonneg (mul_nonneg hs hz.1.le) (sub_nonneg.mpr hh)
    · refine antitoneOn_of_deriv_nonpos (convex_Ici r)
        (fun z _ => (hd z).continuousAt.continuousWithinAt)
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt) ?_
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
      intro z hz
      have hrz : r ≤ z := interior_subset hz
      have hh := ratio hs (mem_Ioi.mpr hr) (mem_Ioi.mpr (hr.trans_le hrz)) hrz
      rw [he z (hr.trans_le hrz)]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs (hr.le.trans hrz)) (sub_nonpos.mpr hh)
  dsimp only [f,c] at hu
  linarith

theorem support (hs : 0 ≤ s) {q : ℍ} (hq : 0 < ‖q‖) (x : ℍ) :
    Real.log (Z s x) - Real.log (Z s q) ≤
      s * radialMean s ‖q‖ / (2*‖q‖) * (‖x‖^2-‖q‖^2) := by
  rw [Z_eq_radial s x,Z_eq_radial s q]
  exact radial hs hq (norm_nonneg _)

end Mettapedia.QuantumTheory.YangMills.SU2WilsonRadialSupport
