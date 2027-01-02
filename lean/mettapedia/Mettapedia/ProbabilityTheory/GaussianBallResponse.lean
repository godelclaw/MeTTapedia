import Mettapedia.ProbabilityTheory.LogConcave
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Response of a Gaussian tail to a shift of the mean

For the unnormalized density exp(-‖x‖²) the Hessian of the mass of
a fixed ball at zero translation is scalar. Its coefficient is minus
twice the boundary density times the volume of the ball. We obtain the
three-dimensional curvature-tail coefficient in the normalization of
variance one half per real coordinate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Real Set Module Metric
open scoped RealInnerProductSpace

namespace Mettapedia.ProbabilityTheory.GaussianBallResponse

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

private lemma differentiate (R t : ℝ) (f : ℝ × V → ℝ) (g : V → ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ∀ x, HasDerivAt (fun s => f (s,x)) (g x) t) :
    HasDerivAt (fun s => ∫ x in closedBall 0 R, f (s,x))
      (∫ x in closedBall 0 R, g x) t := by
  have hc := isCompact_closedBall (0 : V) R
  have hh := LogConcave.hasFDerivAt_integral_compact f hf t hc
  suffices he : (fderiv ℝ (fun s => ∫ x in closedBall (0 : V) R, f (s,x)) t) 1 =
      ∫ x in closedBall (0 : V) R, g x by
    rw [← he, hh.fderiv]
    exact hh.hasDerivAt
  rw [LogConcave.fderiv_integral_compact_apply f hf t 1 hc]
  apply setIntegral_congr_fun hc.measurableSet
  intro x _
  have hx : HasDerivAt (fun s : ℝ => (s,x)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact ((hf.differentiable (by norm_num) (t,x)).hasFDerivAt.comp_hasDerivAt t hx).unique (hg x)

def inside (R : ℝ) (v : V) (t : ℝ) :=
  ∫ x in closedBall 0 R, exp (-‖x - t • v‖^2)

def score (v x : V) (t : ℝ) :=
  exp (-‖x - t • v‖^2) * (2 * ⟪x - t • v, v⟫)

private lemma density_deriv (v x : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (-‖x - s • v‖^2)) (score v x t) t := by
  have h := (hasDerivAt_const t x).sub ((hasDerivAt_id' t).smul_const v)
  simpa [score, inner_neg_right] using h.norm_sq.neg.exp

theorem inside_deriv (R : ℝ) (v : V) (t : ℝ) :
    HasDerivAt (inside R v) (∫ x in closedBall 0 R, score v x t) t :=
  differentiate R t (fun p => exp (-‖p.2 - p.1 • v‖^2)) _
    (by apply ContDiff.exp; apply ContDiff.neg; apply ContDiff.norm_sq ℝ; fun_prop)
    (fun x => density_deriv v x t)

def second (v x : V) :=
  exp (-‖x‖^2) * (4 * ⟪x,v⟫^2 - 2 * ‖v‖^2)

private lemma score_deriv (v x : V) :
    HasDerivAt (score v x) (second v x) 0 := by
  have h := (hasDerivAt_const (0:ℝ) x).sub ((hasDerivAt_id' (0:ℝ)).smul_const v)
  have he := (density_deriv v x 0).mul ((h.inner ℝ (hasDerivAt_const 0 v)).const_mul 2)
  convert! he using 1
  simp [second, score, inner_neg_left]
  ring

theorem inside_second (R : ℝ) (v : V) :
    HasDerivAt (deriv (inside R v)) (∫ x in closedBall 0 R, second v x) 0 := by
  rw [show deriv (inside R v) = _ from funext (fun t => (inside_deriv R v t).deriv)]
  refine differentiate R 0 (fun p => score v p.2 p.1) _ ?_ (score_deriv v)
  unfold score
  have hc : ContDiff ℝ 1 (fun p : ℝ × V => p.2 - p.1 • v) := by fun_prop
  exact (hc.norm_sq ℝ).neg.exp.mul (contDiff_const.mul (hc.inner ℝ contDiff_const))

lemma rotated {v w : V} (h : ‖v‖ = ‖w‖) (R : ℝ) :
    ∫ x in closedBall 0 R, second v x = ∫ x in closedBall 0 R, second w x := by
  let u := (ℝ ∙ (v - w))ᗮ.reflection
  have huv : u v = w := Submodule.reflection_sub h
  have he (x : V) : second w (u x) = second v x := by
    rw [← huv]
    simp [second]
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  rw [← u.measurePreserving.integral_comp u.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    ((closedBall (0 : V) R).indicator (second w))]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [Set.indicator, he]

lemma radial {R : ℝ} (hR : 0 ≤ R) {d : ℕ} (hd : d ≠ 0) :
    ∫ r in Ioc (0:ℝ) R, r^(d-1) * (exp (-r^2)*(4*r^2-2*d)) =
      -2 * R^d * exp (-R^2) := by
  let f (r : ℝ) := -2 * r^d * exp (-r^2)
  have he (r : ℝ) : HasDerivAt f (r^(d-1) * (exp (-r^2)*(4*r^2-2*d))) r := by
    have hh := (((hasDerivAt_id' r).pow d).const_mul (-2)).mul
      ((hasDerivAt_id' r).pow 2).neg.exp
    convert! hh using 1
    simp only [Pi.pow_apply, Pi.neg_apply]
    rw [show r^d = r^(d-1)*r from by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    ring
  rw [← intervalIntegral.integral_of_le hR, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => he r) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [f, zero_pow hd]

variable [Nonempty ι]

theorem integrated_trace (ι : Type*) [Fintype ι] [Nonempty ι] {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in closedBall (0 : EuclideanSpace ℝ ι) R,
      exp (-‖x‖^2) * (4*‖x‖^2-2*(Fintype.card ι : ℝ)) =
    (Fintype.card ι : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ ι) 1) *
      (-2 * R^(Fintype.card ι) * exp (-R^2)) := by
  let d := Fintype.card ι
  let f (r : ℝ) := exp (-r^2) * (4*r^2-2*d)
  have he (x : EuclideanSpace ℝ ι) : (Iic R).indicator f ‖x‖ =
      (closedBall 0 R).indicator (fun y => f ‖y‖) x := by simp [Set.indicator]
  have h := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ ι))
    ((Iic R).indicator f)
  have hz (y : ℝ) : y^(d-1) * (Iic R).indicator f y =
      (Iic R).indicator (fun t => t^(d-1)*f t) y := by
    by_cases hy : y ∈ Iic R <;> simp [hy]
  simp_rw [he, finrank_euclideanSpace, smul_eq_mul, nsmul_eq_mul] at h
  unfold d at hz
  simp_rw [hz] at h
  rw [integral_indicator measurableSet_closedBall, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic, show (∫ y in Ioc (0:ℝ) R, y^(d-1) * f y) = _ from
      radial hR (Fintype.card_ne_zero (α := ι))] at h
  rw [mul_assoc]
  exact h

theorem hessian (v : V) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in closedBall 0 R, second v x =
      ‖v‖^2 * volume.real (ball (0 : V) 1) *
        (-2 * R^(Fintype.card ι) * exp (-R^2)) := by
  classical
  let b (i : ι) : V := ‖v‖ • EuclideanSpace.single i (1 : ℝ)
  let d := Fintype.card ι
  have he (i : ι) : ‖b i‖ = ‖v‖ := by simp [b, norm_smul]
  have hf (x : V) : ∑ i, second (b i) x =
      ‖v‖^2 * (exp (-‖x‖^2) * (4*‖x‖^2-2*d)) := by
    simp only [second, he, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    simp only [b, real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real, mul_pow,
      ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, d]
    ring
  have hi (i : ι) (_ : i ∈ Finset.univ) : IntegrableOn (second (b i)) (closedBall 0 R) := by
    apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    apply Continuous.continuousOn
    unfold second
    exact (continuous_id.norm.pow 2).neg.rexp.mul
      ((continuous_const.mul ((continuous_id.inner continuous_const).pow 2)).sub continuous_const)
  have hsum := integral_finsetSum (μ := volume.restrict (closedBall 0 R))
    (f := fun i x => second (b i) x) _ hi
  simp_rw [hf, fun i => rotated (he i) R] at hsum
  rw [integral_const_mul, integrated_trace ι hR, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at hsum
  exact mul_left_cancel₀ (show (d : ℝ) ≠ 0 by unfold d; positivity)
    (by unfold d; linarith)


/-- The probability of exceeding radius R in dimension three at mean tv
and covariance matrix one half the identity. -/
def outside (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :=
  1 - inside R v t / (√π)^3

theorem outside_eq (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    outside R v t =
      (∫ x in (closedBall 0 R)ᶜ, exp (-‖x - t • v‖^2)) / (√π)^3 := by
  let f (x : EuclideanSpace ℝ (Fin 3)) := exp (-‖x - t • v‖^2)
  have he : ∫ x, f x = (√π)^3 := by
    unfold f
    rw [integral_sub_right_eq_self (fun x => exp (-‖x‖^2)) (t • v),
      Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast pi_pos.le]
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
      («V» := EuclideanSpace ℝ (Fin 3)) (show (0:ℝ) < 1 by norm_num)
    simpa [div_eq_mul_inv, mul_comm] using h
  have hi : Integrable f := by
    by_contra hn
    rw [integral_undef hn] at he
    exact (by positivity : 0 < (√π)^3).ne he
  have h := integral_add_compl (s := closedBall 0 R) measurableSet_closedBall hi
  rw [he] at h
  change 1 - (∫ x in closedBall 0 R, f x) / (√π)^3 =
    (∫ x in (closedBall 0 R)ᶜ, f x) / (√π)^3
  field_simp
  linarith

theorem outside_second (v : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    HasDerivAt (deriv (outside R v)) (8 / (3 * √π) * R^3 * exp (-R^2) * ‖v‖^2) 0 := by
  have he : deriv (outside R v) = fun t => -(deriv (inside R v) t / (√π)^3) := by
    funext t
    unfold outside
    rw [deriv_const_sub, deriv_div_const]
  rw [he]
  have h := (inside_second R v).div_const ((√π)^3)
  rw [hessian v hR, Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity),
    Fintype.card_fin] at h
  convert! h.neg using 1
  field_simp
  rw [Real.sq_sqrt pi_pos.le]
  ring

end Mettapedia.ProbabilityTheory.GaussianBallResponse
