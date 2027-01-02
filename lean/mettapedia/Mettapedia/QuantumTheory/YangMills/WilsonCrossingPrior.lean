/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCrossingRotation

/-!
# Crossing corrections of the older Wilson prior

The primitive action is differentiated along the actual crossing
motion. At positive prefix depth the older score is the conditional
mean of the adjacent normalized kernel score under the previous
Wilson layer.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Finset Filter MeasureTheory
open scoped Classical Quaternion InnerProductSpace Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonCrossingPrior

open StrongCouplingCrossing (Link Plaquette linkAt holonomy)
open WilsonDyadicGeometry (doubleIndex scaleIndex)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonAveragedBlock (Field density density_pos coarseDensity coarseDensity_pos conditionalLaw)
open SU2WilsonAveragedPaths (mean continuous_mean norm_mean_le)
open SU2WilsonAveragedLines (crossingLift)
open SU2WilsonAveragedLinearization (quaternion_inv_star)
open WilsonCrossingRotation
open WilsonRegionalMinimum (wilsonPrefix wilsonPrefix_pos)
open WilsonBlockElimination (normalizedLaw normalizedLaw_eq_tilted_log isProbabilityMeasure_normalizedLaw)
open Mettapedia.ProbabilityTheory.ConditionalMoments

variable {n : ℕ}

private theorem continuous_output_curve (V : ℝ → Field n)
    (hV : ∀ l, Continuous (fun t => quaternion (V t l))) : Continuous V := by
  apply continuous_pi
  intro l
  have h := (continuous_matrix.comp (hV l)).subtype_mk
    (fun t => matrix_mem (quaternion (V t l)) (norm_quaternion _))
  simpa only [Function.comp_def, matrix_quaternion, Subtype.coe_eta] using h

private def outputRate (s : ℝ) (V : ℝ → Field n) (t : ℝ) (Y : Field (doubleIndex n)) : ℝ :=
  -s * ∑ e : Link 4 n, ⟪deriv (fun r => quaternion (V r e)) t, mean Y e⟫_ℝ

private theorem continuous_outputRate (s : ℝ) (V : ℝ → Field n)
    (hV : ∀ e, ContDiff ℝ 2 (fun t => quaternion (V t e))) :
    Continuous (fun p : ℝ × Field (doubleIndex n) => outputRate s V p.1 p.2) := by
  unfold outputRate
  apply continuous_const.mul
  exact continuous_finsetSum _ fun e _ =>
    (((hV e).continuous_deriv (by norm_num)).comp continuous_fst).inner
      ((continuous_mean e).comp continuous_snd)

/-- Differentiation of the generated density takes its expectation under
the exact reverse conditional law, including its denominator. -/
theorem hasDerivAt_negLogCoarseDensity_output (s : ℝ)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀ Y,0 < W Y)
    (V : ℝ → Field n) (hV : ∀ e, ContDiff ℝ 2 (fun t => quaternion (V t e))) (t : ℝ) :
    HasDerivAt (fun r => -Real.log (coarseDensity n s W (V r)))
      (∫ Y,(-s * ∑ e : Link 4 n, ⟪deriv (fun r => quaternion (V r e)) t,mean Y e⟫_ℝ)
        ∂conditionalLaw n s W (V t)) t := by
  let f (r : ℝ) (Y : Field (doubleIndex n)) := W Y*density n s (V r,Y)
  let df (r : ℝ) (Y : Field (doubleIndex n)) := f r Y * (-outputRate s V r Y)
  have hVc : Continuous V := continuous_output_curve V (fun e => (hV e).continuous)
  have hf : Continuous f.uncurry := by unfold Function.uncurry f; fun_prop
  have hdf : Continuous df.uncurry := hf.mul (continuous_outputRate s V hV).neg
  have hd (r : ℝ) (Y : Field (doubleIndex n)) : HasDerivAt (fun u => f u Y) (df r Y) r := by
    have h := (hasDerivAt_negLogDensity_output s Y V
      (fun e => deriv (fun u => quaternion (V u e)) r) r
      (fun e => ((hV e).differentiable (by norm_num) r).hasDerivAt)).neg.exp
    change HasDerivAt (fun u => Real.exp (-(-Real.log (density n s (V u,Y))))) _ r at h
    simp only [Pi.neg_apply, neg_neg, Real.exp_log (density_pos _ _ _)] at h
    exact (h.const_mul (W Y)).congr_deriv (by unfold df f outputRate; ring)
  have ha := Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    volume f df hf hdf hd t
  change HasDerivAt (fun r => coarseDensity n s W (V r)) _ t at ha
  have hlog := (ha.log (coarseDensity_pos n s W hW (V t)).ne').neg
  refine hlog.congr_deriv ?_
  let Q : C(Field (doubleIndex n),ℝ) := ⟨f t, by unfold f; fun_prop⟩
  have hQ (Y : Field (doubleIndex n)) : 0 < Q Y := mul_pos (hW Y) (density_pos _ _ _)
  change -((∫ Y,df t Y)/(∫ Y,Q Y)) =
    ∫ Y,outputRate s V t Y ∂normalizedLaw volume Q
  rw [normalizedLaw_eq_tilted_log volume Q hQ,
    Mettapedia.ProbabilityTheory.ConditionalMoments.integral_tilted_eq_ratio]
  simp only [Real.exp_log (hQ _)]
  have he (Y : Field (doubleIndex n)) : df t Y = -(Q Y*outputRate s V t Y) := by
    change f t Y*(-outputRate s V t Y) = _
    rw [mul_neg]
    rfl
  simp_rw [he, integral_neg, neg_div, neg_neg]

/-! ## Actual split of the generated prefix -/

private theorem density_succ_of_family (A : (k : ℕ) → C(Field k,ℝ)) (n : ℕ) (s : ℝ) (h : ℕ) :
    SU2WilsonAveragedChain.density n s (h+1) (A (scaleIndex n (h+1))) =
      coarseDensity n s
        (SU2WilsonAveragedChain.density (doubleIndex n) s h (A (scaleIndex (doubleIndex n) h))) := by
  induction h generalizing A with
  | zero => rfl
  | succ h ih =>
    exact ih (fun k => coarseDensity k s (A (doubleIndex k)))

/-- The previous Wilson layer has the same starting coupling and the
same normalized kernel width as the prescribed chain. -/
theorem wilsonPrefix_succ (n h : ℕ) (β : ℝ) :
    wilsonPrefix n (h+1) β = coarseDensity (doubleIndex (doubleIndex n)) (4*β)
      (wilsonPrefix (doubleIndex n) h β) := by
  exact density_succ_of_family (fun k => WilsonLocalResponse.realDensity
    (SU2BoundaryResponse.model k univ) (SU2BoundaryResponse.model_continuous k univ) β) _ _ h

/-! ## Previous-layer score and its local bound -/

/-- The older adjacent kernel sees the physical crossing motion in its
output field. This score retains its actual sixteen path mean. -/
def previousKernelScore (s : ℝ) (X : Field (doubleIndex n)) (a : Link 4 n → Vector)
    (Y : Field (doubleIndex (doubleIndex n))) : ℝ :=
  -s * ∑ e : Link 4 (doubleIndex n), ⟪correctionTangent X a e,mean Y e⟫_ℝ

theorem hasDerivAt_previousKernelScore (s : ℝ) (X : Field (doubleIndex n))
    (a : Link 4 n → Vector) (Y : Field (doubleIndex (doubleIndex n))) :
    HasDerivAt (fun t => -Real.log (density (doubleIndex n) s (correctionCurve X a t,Y)))
      (previousKernelScore s X a Y) 0 :=
  hasDerivAt_negLogDensity_output s Y _ _ 0
    (fun e => ((contDiff_correctionCurve X a e).differentiable (by norm_num) 0).hasDerivAt)

theorem hasDerivAt_wilsonPrefix_succ (n h : ℕ) (β : ℝ)
    (X : Field (doubleIndex (doubleIndex n))) (a : Link 4 (doubleIndex n) → Vector) :
    HasDerivAt (fun t => -Real.log (wilsonPrefix n (h+1) β (correctionCurve X a t)))
      (∫ Y,previousKernelScore (4*β) X a Y ∂
        conditionalLaw (doubleIndex (doubleIndex n)) (4*β) (wilsonPrefix (doubleIndex n) h β) X) 0 := by
  rw [wilsonPrefix_succ]
  simpa only [previousKernelScore, correctionTangent, correctionCurve_zero] using
    hasDerivAt_negLogCoarseDensity_output (4*β) (wilsonPrefix (doubleIndex n) h β)
      (wilsonPrefix_pos _ _ _) (correctionCurve X a) (contDiff_correctionCurve X a) 0

private lemma crossingLift_norm_nonneg (a : Link 4 n → Vector) (e : Link 4 (doubleIndex n)) :
    0 ≤ crossingLift (fun l => ‖a l‖) e := by
  unfold crossingLift
  split <;> positivity

private lemma norm_sub_pin_le (X : Field n) (Y : Field (doubleIndex n)) (e : Link 4 n) :
    ‖mean Y e - quaternion (X e)‖^2 ≤ 2*pinDefect X Y e := by
  have h : ‖mean Y e‖^2 ≤ 1 := by
    nlinarith only [norm_nonneg (mean Y e), norm_mean_le Y e]
  rw [norm_sub_sq_real, norm_quaternion, pinDefect, SU2WilsonAveragedKernel.pairing]
  nlinarith only [h, real_inner_comm (mean Y e) (quaternion (X e))]

private lemma correctionTangent_mul_norm_le (X : Field (doubleIndex n)) (a : Link 4 n → Vector)
    (e : Link 4 (doubleIndex n)) (q : ℍ) :
    ‖correctionTangent X a e‖*‖q‖ ≤
      crossingLift (fun l => ‖a l‖) e * (correctionLegPotential X e + ‖q‖^2) := by
  let p := correctionLegPotential X e
  let c := crossingLift (fun l => ‖a l‖) e
  have hp := Real.sq_sqrt (correctionLegPotential_nonneg X e)
  have h : 2*Real.sqrt p*‖q‖ ≤ p+‖q‖^2 := by
    nlinarith only [hp, sq_nonneg (Real.sqrt p-‖q‖)]
  have hnorm := mul_le_mul_of_nonneg_right (correctionTangent_norm_le X a e) (norm_nonneg q)
  refine hnorm.trans ?_
  change 2*Real.sqrt p*c*‖q‖ ≤ c*(p+‖q‖^2)
  calc
    _ = c*(2*Real.sqrt p*‖q‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (crossingLift_norm_nonneg a e)

/-- Prior generation introduces a path-to-pin defect at the adjacent
scale. The constants precede both the volume and the prefix depth. -/
theorem previousKernelScore_abs_le {s : ℝ} (hs : 0 ≤ s)
    (X : Field (doubleIndex n)) (a : Link 4 n → Vector)
    (Y : Field (doubleIndex (doubleIndex n))) :
    |previousKernelScore s X a Y| ≤ s*∑ e : Link 4 (doubleIndex n),
      crossingLift (fun l => ‖a l‖) e*(correctionLegPotential X e+2*pinDefect X Y e) := by
  rw [previousKernelScore, abs_mul, abs_neg, abs_of_nonneg hs]
  apply mul_le_mul_of_nonneg_left _ hs
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro e _
  have h : ⟪correctionTangent X a e,mean Y e⟫_ℝ =
      ⟪correctionTangent X a e,mean Y e-quaternion (X e)⟫_ℝ := by
    rw [inner_sub_right, correctionTangent_inner_zero, sub_zero]
  rw [h]
  refine (abs_real_inner_le_norm _ _).trans
    ((correctionTangent_mul_norm_le X a e _).trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add_right (norm_sub_pin_le X Y e) _)
    (crossingLift_norm_nonneg a e)

private lemma conditionalLaw_probability (s : ℝ) (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀ Y,0 < W Y) (X : Field n) : IsProbabilityMeasure (conditionalLaw n s W X) :=
  isProbabilityMeasure_normalizedLaw volume _ (fun Y => mul_pos (hW Y) (density_pos _ _ _))

/-- The actual prior score at any positive depth is controlled by only
the held local legs and the adjacent reverse mismatch moments. -/
theorem wilsonPrefix_succ_score_abs_le (n h : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (X : Field (doubleIndex (doubleIndex n))) (a : Link 4 (doubleIndex n) → Vector) :
    let ν := conditionalLaw (doubleIndex (doubleIndex n)) (4*β) (wilsonPrefix (doubleIndex n) h β) X
    |deriv (fun t => -Real.log (wilsonPrefix n (h+1) β (correctionCurve X a t))) 0| ≤
      (4*β)*∑ e : Link 4 (doubleIndex (doubleIndex n)), crossingLift (fun l => ‖a l‖) e*
        (correctionLegPotential X e+2*(∫ Y,pinDefect X Y e ∂ν)) := by
  intro ν
  let s := 4*β
  have hs : 0 ≤ s := by dsimp [s]; positivity
  let : IsProbabilityMeasure ν := conditionalLaw_probability s (wilsonPrefix (doubleIndex n) h β)
    (wilsonPrefix_pos _ _ _) X
  let c (e : Link 4 (doubleIndex (doubleIndex n))) := crossingLift (fun l => ‖a l‖) e
  let d (e : Link 4 (doubleIndex (doubleIndex n))) := correctionLegPotential X e
  let m (e : Link 4 (doubleIndex (doubleIndex n))) := fun Y => pinDefect X Y e
  let R := previousKernelScore s X a
  have dm (e : Link 4 (doubleIndex (doubleIndex n))) : Integrable (m e) ν := by
    have hc := (continuous_pinDefect (n := doubleIndex (doubleIndex n)) e).comp'
      (continuous_const.prodMk continuous_id : Continuous (fun Y : Field (doubleIndex
        (doubleIndex (doubleIndex n))) => (X,Y)))
    exact CompactTransferGap.IntegralKernel.integrable_continuous_fun ν hc
  have hterm (e : Link 4 (doubleIndex (doubleIndex n))) :
      Integrable (fun Y => c e*(d e+2*m e Y)) ν :=
    ((integrable_const _).add ((dm e).const_mul 2)).const_mul _
  rw [(hasDerivAt_wilsonPrefix_succ n h β X a).deriv]
  change |∫ Y,R Y ∂ν| ≤ s*∑ e,c e*(d e+2*(∫ Y,m e Y ∂ν))
  calc
    _ ≤ ∫ Y,‖R Y‖ ∂ν := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm R
    _ ≤ ∫ Y,s*∑ e,c e*(d e+2*m e Y) ∂ν := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((integrable_finsetSum _ fun e _ => hterm e).const_mul s)
      exact ae_of_all _ fun Y => by
        simpa only [Real.norm_eq_abs,R,c,d,m] using previousKernelScore_abs_le hs X a Y
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun e _ => hterm e)]
      congr 1
      apply sum_congr rfl
      intro e _
      rw [integral_const_mul, integral_add (integrable_const _) ((dm e).const_mul 2),
        integral_const_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

private theorem measurable_previousKernelScore {Z : Type*} [MeasurableSpace Z]
    (s : ℝ) (a : Link 4 n → Vector)
    {X : Z → Field (doubleIndex n)} {Y : Z → Field (doubleIndex (doubleIndex n))}
    (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun z => previousKernelScore s (X z) a (Y z)) := by
  unfold previousKernelScore
  apply measurable_const.mul
  refine Finset.measurable_sum _ fun e _ => ?_
  have hc : Continuous (fun q : ℍ × ℍ => ⟪q.1,q.2⟫_ℝ) :=
    continuous_fst.inner continuous_snd
  have h := hc.measurable.comp
    (((measurable_correctionTangent a e).comp hX).prodMk ((continuous_mean e).measurable.comp hY))
  exact h

private lemma previousKernelScore_uniform {s : ℝ} (hs : 0 ≤ s) (a : Link 4 n → Vector)
    (X : Field (doubleIndex n)) (Y : Field (doubleIndex (doubleIndex n))) :
    ‖previousKernelScore s X a Y‖ ≤
      s*∑ e : Link 4 (doubleIndex n), crossingLift (fun l => ‖a l‖) e*6 := by
  rw [Real.norm_eq_abs]
  refine (previousKernelScore_abs_le hs X a Y).trans ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ?_) hs
  apply mul_le_mul_of_nonneg_left _ (crossingLift_norm_nonneg a e)
  have hm := SU2WilsonAveragedKernel.abs_pairing_le (X e) (mean Y e)
  have hh := (abs_le.mp hm).1
  unfold pinDefect
  linarith only [hh, norm_mean_le Y e, correctionLegPotential_le_two X e]

section Disintegration

variable {X Y : Type*}
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

private theorem integral_normalizedLaw_disintegration (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (P : C(X,ℝ)) (L : C(X × Y,ℝ))
    (hP : ∀ x,0 < P x) (hL : ∀ q,0 < L q) (hM : ∀ x,(∫ y,L (x,y) ∂ν)=P x)
    (G : X × Y → ℝ) (hG : Measurable G) (B : ℝ) (hB : ∀ q,‖G q‖ ≤ B) :
    (∫ q,G q ∂normalizedLaw (μ.prod ν) L) =
      ∫ x,(∫ y,G (x,y) ∂normalizedLaw ν (L.curry x)) ∂normalizedLaw μ P := by
  let H (q : X × Y) := Real.log (L q)
  have hc : Continuous H := L.continuous.log (fun q => (hL q).ne')
  have hm : fiberMarginal μ ν H = normalizedLaw μ P := by
    rw [fiberMarginal, normalizedLaw_eq_tilted_log _ P hP]
    congr 1
    funext x
    simp only [fiberLogPartition, H, Real.exp_log (hL _), hM x]
  have hf (x : X) : ν.tilted (fun y => H (x,y)) = normalizedLaw ν (L.curry x) :=
    (normalizedLaw_eq_tilted_log ν (L.curry x) (fun y => hL (x,y))).symm
  have hi := integral_tilted_disintegration_bounded μ ν H G hc hG B hB
  simp_rw [hm, hf] at hi
  rw [normalizedLaw_eq_tilted_log _ L hL]
  exact hi

omit [CompactSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
private theorem normalizedLaw_mul_fixed (ν : Measure Y) (Q R : C(Y,ℝ))
    (hQ : ∀ y,0 < Q y) {c : ℝ} (hc : 0 < c) (hR : ∀ y,R y=Q y*c) :
    normalizedLaw ν R = normalizedLaw ν Q := by
  have hRp (y : Y) : 0 < R y := (hR y).symm ▸ mul_pos (hQ y) hc
  have hlog (y : Y) : Real.log (R y)=Real.log (Q y)+Real.log c := by
    rw [hR, Real.log_mul (hQ y).ne' hc.ne']
  rw [normalizedLaw_eq_tilted_log _ R hRp, normalizedLaw_eq_tilted_log _ Q hQ]
  simp_rw [hlog, tilted_add_const]

end Disintegration

/-! ## The signed test under the actual pinned law -/

open SU2WilsonAveragedRooted (RootIndex RootConfig rootedSection)
open WilsonKernelGaugeOrbit (fillRoots)

abbrev PinnedVariables (n : ℕ) (S : Finset (RootIndex n)) :=
  ({i : RootIndex n // i ∉ S} → SU2) × Field (doubleIndex (doubleIndex n))

/-- The pinned joint weight with one more older field retained. -/
def wilsonPinnedPreviousWeight (h : ℕ) (β : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (u : RootConfig n) :
    C(PinnedVariables n S × Field (doubleIndex (doubleIndex (doubleIndex n))),ℝ) :=
  ⟨fun q =>
    let U := rootedSection n V (fillRoots S u q.1.1)
    wilsonPrefix (doubleIndex n) h β q.2 *
      density (doubleIndex (doubleIndex n)) (4*β) (q.1.2,q.2) *
        (density (doubleIndex n) (4*β) (U,q.1.2)*density n (4*β) (V,U)),
    by fun_prop⟩

private theorem wilsonPinnedPreviousWeight_pos (h : ℕ) (β : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (u : RootConfig n)
    (q : PinnedVariables n S × Field (doubleIndex (doubleIndex (doubleIndex n)))) :
    0 < wilsonPinnedPreviousWeight h β V S u q :=
  mul_pos (mul_pos (wilsonPrefix_pos _ _ _ _) (density_pos _ _ _))
    (mul_pos (density_pos _ _ _) (density_pos _ _ _))

private theorem wilsonPinnedPreviousWeight_marginal (h : ℕ) (β : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (u : RootConfig n) (x : PinnedVariables n S) :
    (∫ y,wilsonPinnedPreviousWeight h β V S u (x,y)) =
      wilsonPinnedJointWeight (h+1) β V S u x := by
  let s := 4*β
  let W := wilsonPrefix (doubleIndex n) h β
  let U := rootedSection n V (fillRoots S u x.1)
  let A := density (doubleIndex n) s (U,x.2)*density n s (V,U)
  change (∫ y,(W y*density (doubleIndex (doubleIndex n)) s (x.2,y))*A) =
    wilsonPrefix n (h+1) β x.2 * density (doubleIndex n) s (U,x.2)*density n s (V,U)
  rw [integral_mul_const]
  change coarseDensity (doubleIndex (doubleIndex n)) s W x.2*A = _
  rw [← wilsonPrefix_succ]
  exact (mul_assoc _ _ _).symm

private theorem wilsonPinnedPreviousWeight_conditional (h : ℕ) (β : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (u : RootConfig n) (x : PinnedVariables n S) :
    normalizedLaw volume ((wilsonPinnedPreviousWeight h β V S u).curry x) =
      conditionalLaw (doubleIndex (doubleIndex n)) (4*β) (wilsonPrefix (doubleIndex n) h β) x.2 := by
  let W := wilsonPrefix (doubleIndex n) h β
  let Q := (WilsonKernelTransport.joint volume (SU2WilsonAveragedBlock.kernel
    (doubleIndex (doubleIndex n)) (4*β)) W).curry x.2
  let U := rootedSection n V (fillRoots S u x.1)
  let A := density (doubleIndex n) (4*β) (U,x.2)*density n (4*β) (V,U)
  change _ = normalizedLaw volume Q
  exact normalizedLaw_mul_fixed volume Q _ (fun y => mul_pos (wilsonPrefix_pos _ _ _ y)
    (density_pos _ _ _)) (c := A) (mul_pos (density_pos _ _ _) (density_pos _ _ _)) (fun _ => rfl)

/-- Testing the older score against a pinned mark keeps precisely the
adjacent conditional law. A centered mark gives the signed pairing
needed in the pinned covariance. -/
theorem integral_wilsonPinnedPreviousScore (h : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (V : Field n) (S : Finset (RootIndex n)) (u : RootConfig n)
    (a : Link 4 (doubleIndex n) → Vector) (F : C(PinnedVariables n S,ℝ)) :
    let μ : Measure (PinnedVariables n S) := volume.prod volume
    let P := wilsonPinnedJointWeight (h+1) β V S u
    let L := wilsonPinnedPreviousWeight h β V S u
    (∫ p,F p*deriv (fun t => -Real.log (wilsonPrefix n (h+1) β (correctionCurve p.2 a t))) 0
      ∂normalizedLaw μ P) =
    ∫ q,F q.1*previousKernelScore (n := doubleIndex n) (4*β) q.1.2 a q.2
      ∂normalizedLaw (μ.prod volume) L := by
  intro μ P L
  let X := PinnedVariables n S
  let Y := Field (doubleIndex (doubleIndex (doubleIndex n)))
  let s := 4*β
  have hs : 0 ≤ s := by dsimp [s]; positivity
  let : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure ((volume : Measure ({i : RootIndex n // i ∉ S} → SU2)).prod
      (volume : Measure (Field (doubleIndex (doubleIndex n)))))
    infer_instance
  let : IsProbabilityMeasure (volume : Measure Y) := by
    change IsProbabilityMeasure (volume : Measure (Field (doubleIndex (doubleIndex (doubleIndex n)))))
    infer_instance
  let G (q : X × Y) := F q.1*previousKernelScore (n := doubleIndex n) s q.1.2 a q.2
  have hF : Measurable (fun q : X × Y => F q.1) := F.continuous.measurable.comp measurable_fst
  have hz : Measurable (fun q : X × Y => q.1.2) := measurable_snd.comp measurable_fst
  have hY : Measurable (fun q : X × Y => q.2) := measurable_snd
  have hR := measurable_previousKernelScore (n := doubleIndex n) s a hz hY
  have hG : Measurable G := by
    unfold G
    exact hF.mul hR
  have hB (q : X × Y) : ‖G q‖ ≤
      ‖F‖*(s*∑ e : Link 4 (doubleIndex (doubleIndex n)), crossingLift (fun l => ‖a l‖) e*6) := by
    dsimp only [G]
    rw [norm_mul]
    exact mul_le_mul (F.norm_coe_le_norm _) (previousKernelScore_uniform (n := doubleIndex n) hs a q.1.2 q.2)
      (norm_nonneg _) (norm_nonneg _)
  have hi := integral_normalizedLaw_disintegration (X := X) (Y := Y) μ (volume : Measure Y) P L
    (wilsonPinnedJointWeight_pos (h+1) β V S u) (wilsonPinnedPreviousWeight_pos h β V S u)
    (wilsonPinnedPreviousWeight_marginal h β V S u) G hG _ hB
  change _ = ∫ q,G q ∂normalizedLaw (μ.prod (volume : Measure Y)) L
  refine Eq.trans ?_ hi.symm
  apply integral_congr_ae
  refine ae_of_all _ fun (x : X) => ?_
  calc
    _ = F x * (∫ y,previousKernelScore (n := doubleIndex n) s x.2 a y
        ∂normalizedLaw volume (L.curry x)) := by
      change F x * deriv (fun t => -Real.log (wilsonPrefix n (h+1) β (correctionCurve x.2 a t))) 0 =
        F x * (∫ y,previousKernelScore (n := doubleIndex n) s x.2 a y
          ∂normalizedLaw volume ((wilsonPinnedPreviousWeight h β V S u).curry x))
      rw [(hasDerivAt_wilsonPrefix_succ n h β x.2 a).deriv,
        wilsonPinnedPreviousWeight_conditional h β V S u x]
    _ = _ := (integral_const_mul _ _).symm

/-! ## Original Wilson action -/

private theorem holonomy_correction_deriv (X : Field (doubleIndex n))
    (a : Link 4 n → Vector) (p : Plaquette 4 (doubleIndex n)) :
    ∃ J : ℍ, HasDerivAt (fun t : ℝ => quaternion
        (holonomy (fun i => correctionCurve X a t (linkAt p i)))) J 0 ∧
      ‖J‖ ≤ ∑ i : Fin 4, ‖correctionTangent X a (linkAt p i)‖ := by
  let x (i : Fin 4) (t : ℝ) := quaternion (correctionCurve X a t (linkAt p i))
  let u (i : Fin 4) := quaternion (X (linkAt p i))
  let j (i : Fin 4) := correctionTangent X a (linkAt p i)
  have hx (i : Fin 4) : x i 0 = u i := by simp only [x,u,correctionCurve_zero]
  have h (i : Fin 4) : HasDerivAt (x i) (j i) 0 :=
    ((contDiff_correctionCurve X a (linkAt p i)).differentiable (by norm_num) 0).hasDerivAt
  let J₁ := j 0*u 1+u 0*j 1
  let J₂ := J₁*star (u 2)+(u 0*u 1)*star (j 2)
  let J := J₂*star (u 3)+(u 0*u 1*star (u 2))*star (j 3)
  have hd := ((((h 0).fun_mul (h 1)).fun_mul (h 2).star).fun_mul (h 3).star)
  refine ⟨J, ?_, ?_⟩
  · simp only [hx] at hd
    simpa only [J,J₂,J₁,x,holonomy,quaternion_mul,quaternion_inv_star] using hd
  · have hu (i : Fin 4) : ‖u i‖=1 := norm_quaternion _
    have h₁ : ‖J₁‖ ≤ ‖j 0‖+‖j 1‖ := by
      dsimp only [J₁]
      exact (norm_add_le _ _).trans_eq (by simp only [norm_mul,hu,mul_one,one_mul])
    have h₂ : ‖J₂‖ ≤ ‖j 0‖+‖j 1‖+‖j 2‖ := by
      dsimp only [J₂]
      refine (norm_add_le _ _).trans ?_
      simpa only [norm_mul,norm_star,hu,mul_one,one_mul] using add_le_add_left h₁ ‖j 2‖
    dsimp only [J]
    refine (norm_add_le _ _).trans ?_
    simpa only [norm_mul,norm_star,hu,mul_one,one_mul,Fin.sum_univ_four,j,add_assoc] using
      add_le_add_left h₂ ‖j 3‖

/-- The actual plaquette derivative charges only its physical boundary
and the held head neighborhoods of the moving links. -/
theorem plaquette_correction_deriv_abs_le (X : Field (doubleIndex n))
    (a : Link 4 n → Vector) (p : Plaquette 4 (doubleIndex n)) :
    let ψ := potential (holonomy (fun i => X (linkAt p i)))
    |deriv (fun t : ℝ => potential (holonomy (fun i => correctionCurve X a t (linkAt p i)))) 0| ≤
      ∑ i : Fin 4, crossingLift (fun l => ‖a l‖) (linkAt p i)*
        (correctionLegPotential X (linkAt p i)+2*ψ) := by
  intro ψ
  let Q (t : ℝ) : SU2 := holonomy (fun i => correctionCurve X a t (linkAt p i))
  obtain ⟨J,hJ,hJbound⟩ := holonomy_correction_deriv X a p
  let q := quaternion (Q 0)-1
  have hsub : HasDerivAt (fun t => quaternion (Q t)-1) J 0 := hJ.sub_const _
  have hd := ((hsub.inner ℝ hsub).const_mul (1/2:ℝ))
  have he : (fun t : ℝ => (1/2:ℝ)*⟪quaternion (Q t)-1,quaternion (Q t)-1⟫_ℝ) =
      fun t => potential (Q t) := by
    funext t
    rw [real_inner_self_eq_norm_sq, norm_quaternion_sub_one_sq]
    ring
  rw [he] at hd
  have hder : deriv (fun t : ℝ => potential (Q t)) 0 = ⟪J,q⟫_ℝ := by
    rw [hd.deriv]
    change (1/2:ℝ)*(⟪q,J⟫_ℝ+⟪J,q⟫_ℝ)=_
    linarith only [real_inner_comm q J]
  change |deriv (fun t => potential (Q t)) 0| ≤ _
  rw [hder]
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right hJbound (norm_nonneg q)).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  have hq : ‖q‖^2 = 2*ψ := by
    dsimp only [q,Q,ψ]
    rw [correctionCurve_zero, norm_quaternion_sub_one_sq]
  rw [← hq]
  exact correctionTangent_mul_norm_le X a (linkAt p i) q

theorem wilsonPrefix_zero_apply (n : ℕ) (β : ℝ) (X : Field (doubleIndex (doubleIndex n))) :
    wilsonPrefix n 0 β X =
      Real.exp (-β*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex (doubleIndex n)) X) := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply, mul_sum, Real.exp_sum]
  change (∏ p, Real.exp (-β*StrongCouplingCrossing.potential
    ((SU2BoundaryResponse.model (doubleIndex (doubleIndex n)) univ).φ p) p X)) = _
  apply prod_congr rfl
  intro p _
  simp only [SU2BoundaryResponse.model, InhomogeneousWilsonCrossing.Model.masked,
    StrongCouplingCrossing.potential, mem_univ, ite_true]
  rfl

/-- The original Wilson prior score has a uniform local bound at the
primitive layer, with the starting coupling and all plaquettes intact. -/
theorem wilsonPrefix_zero_score_abs_le (n : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (X : Field (doubleIndex (doubleIndex n))) (a : Link 4 (doubleIndex n) → Vector) :
    |deriv (fun t => -Real.log (wilsonPrefix n 0 β (correctionCurve X a t))) 0| ≤
      β*∑ p : Plaquette 4 (doubleIndex (doubleIndex n)), ∑ i : Fin 4,
        crossingLift (fun l => ‖a l‖) (linkAt p i)*(correctionLegPotential X (linkAt p i)+
          2*potential (holonomy (fun j => X (linkAt p j)))) := by
  let Φ (p : Plaquette 4 (doubleIndex (doubleIndex n))) (t : ℝ) :=
    potential (holonomy (fun i => correctionCurve X a t (linkAt p i)))
  have he :
      (fun t => -Real.log (wilsonPrefix n 0 β (correctionCurve X a t))) =
        fun t => β*∑ p, Φ p t := by
    funext t
    rw [wilsonPrefix_zero_apply, Real.log_exp, neg_mul, neg_neg,
      SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  have hΦ (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
      DifferentiableAt ℝ (Φ p) 0 := by
    obtain ⟨J,hJ,_⟩ := holonomy_correction_deriv X a p
    have h := SU2WilsonCoordinates.realCLM.hasFDerivAt.comp_hasDerivAt 0 hJ
    have hpot (t : ℝ) : Φ p t = 1-SU2WilsonCoordinates.realCLM
        (quaternion (holonomy (fun i => correctionCurve X a t (linkAt p i)))) := by
      dsimp only [Φ]
      rw [SU2WilsonBlockIntegration.Thermal.potential_eq, scalar_eq_quaternion_re, realCLM_apply]
    rw [funext hpot]
    exact ((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub h).differentiableAt
  have hd := (HasDerivAt.fun_sum (u := (univ : Finset (Plaquette 4 (doubleIndex (doubleIndex n)))))
    (fun p _ => (hΦ p).hasDerivAt)).const_mul β
  rw [he, hd.deriv, abs_mul, abs_of_nonneg hβ]
  apply mul_le_mul_of_nonneg_left _ hβ
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun p _ => plaquette_correction_deriv_abs_le X a p

end Mettapedia.QuantumTheory.YangMills.WilsonCrossingPrior
