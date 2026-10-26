import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedThermalResponse
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFiniteEnergy
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRelativeEntropy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The leading local interaction of the actual averaged Haar normalizer

The normalized kernel is unchanged. Its exact radial correction is split
into the retained interaction `(3/2) * (1-r)` and a remainder bounded by a
quadratic defect and inverse-width times defect on `r >= 1/2`. Local
Wilson curvature controls that defect. Zero and small centers remain an
explicit bad-region contribution; no current-law activity estimate is
assumed or inferred.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
noncomputable section
open MeasureTheory Finset Set Filter
open scoped Quaternion Topology InnerProductSpace ContDiff
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerExtraction
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedPaths SU2WilsonAveragedBlock SU2WilsonAveragedHessian
open SU2WilsonAveragedKernel SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedClassical SU2WilsonAveragedLaplace SU2WilsonAveragedRelativeEntropy
open SU2WilsonAveragedThermalResponse SU2WilsonAveragedFiniteEnergy
open WilsonBlockElimination CompactTransferGap

/-- The retained leading term is subtracted, not discarded from the law. -/
def remainder (s r : ℝ) : ℝ := radialRemainder s r-(3/2:ℝ)*(1-r)

private lemma log_error_rate {s r : ℝ} (hs : 0<s) (hr : (1/2:ℝ)≤r) :
    |s*(radialMean s r-1)+3/(2*r)|≤256/s := by
  apply (le_div_iff₀ hs).mpr
  have he : (s*(radialMean s r-1)+3/(2*r))*s=
      s^2*(radialMean s r-1)+3*s/(2*r) := by ring
  calc
    _ = |(s*(radialMean s r-1)+3/(2*r))*s| := by rw [abs_mul,abs_of_pos hs]
    _ ≤ _ := by rw [he];exact radialMean_center_leading_error hs hr

/-- The leading logarithmic interaction is fixed by the actual SU(2)
Haar Ward identity, uniformly before the center and the kernel width. -/
theorem radial_log_error {s r : ℝ} (hs : 0<s) (hr : (1/2:ℝ)≤r) (hr1 : r≤1) :
    |radialRemainder s r+(3/2:ℝ)*Real.log r|≤(256/s)*(1-r) := by
  let f : ℝ → ℝ := fun x=>radialRemainder s x+(3/2:ℝ)*Real.log x
  let rate : ℝ → ℝ := fun x=>s*(radialMean s x-1)+3/(2*x)
  have hd (x : ℝ) (hx : 0<x) : HasDerivAt f (rate x) x := by
    convert (hasDerivAt_radialRemainder s x).add ((Real.hasDerivAt_log hx.ne').const_mul (3/2:ℝ)) using 1 <;> try rfl
    dsimp only [rate]
    ring
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' (a:=r) (b:=1) (f:=f) (f':=rate)
    (fun x hx=>(hd x (lt_of_lt_of_le (by linarith : 0<r) hx.1)).hasDerivWithinAt)
    (fun x hx=>by rw [Real.norm_eq_abs];exact log_error_rate hs (hr.trans hx.1))
    1 ⟨hr1,le_rfl⟩
  have hf1 : f 1=0 := by simp [f,radialRemainder]
  rw [hf1,zero_sub,norm_neg,Real.norm_eq_abs] at hh
  exact hh

/-- After retaining the explicit leading term, the actual normalizer
has a quadratic-defect and inverse-width remainder. -/
theorem remainder_regular {s r : ℝ} (hs : 0<s) (hr : (1/2:ℝ)≤r) (hr1 : r≤1) :
    |remainder s r|≤(256/s)*(1-r)+3*(1-r)^2 := by
  have hd0 : 0≤1-r := by linarith
  have hd1 : |1-r|<1 := by rw [abs_of_nonneg hd0];linarith
  have hl := Real.abs_log_sub_add_sum_range_le hd1 1
  norm_num only [sum_range_succ,sum_range_zero,pow_one,Nat.cast_zero,zero_add,
    Nat.cast_one,div_one,zero_add,Nat.reduceAdd] at hl
  rw [abs_of_nonneg hd0] at hl
  have hlog : |(1-r)+Real.log r|≤2*(1-r)^2 := by
    have he : 1-(1-r)=r := by ring
    rw [he] at hl
    exact hl.trans ((div_le_iff₀ (show 0<r by linarith)).mpr (by nlinarith [sq_nonneg (1-r)]))
  have he : remainder s r=(radialRemainder s r+(3/2:ℝ)*Real.log r)-
      (3/2:ℝ)*((1-r)+Real.log r) := by unfold remainder;ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2)]
  have h1:=radial_log_error hs hr hr1
  have h2:=mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ)≤3/2)
  linarith only [h1,h2]

@[fun_prop] lemma continuous_remainder (s : ℝ) : Continuous (remainder s) := by
  have hR : Continuous (radialRemainder s) := continuous_iff_continuousAt.mpr
    (fun r=>(hasDerivAt_radialRemainder s r).continuousAt)
  exact hR.sub (continuous_const.mul (continuous_const.sub continuous_id))

/-- This is an exact decomposition of the existing normalized kernel
cost; the leading interaction remains on the right. -/
theorem relativeKernelCost_split (s : ℝ) (q : ℍ) (v : SU2) :
    relativeKernelCost s q v=s*(‖q‖-pairing v q)+
      (3/2:ℝ)*(1-‖q‖)+remainder s ‖q‖ := by
  rw [relativeKernelCost_eq]
  unfold remainder
  ring

/-- The actual Wilson joint Haar cost retains both the leading
normalizer interaction and its nonlinear remainder, with no approximation. -/
theorem jointCost_split {n : ℕ} (β α : ℝ) (V : Field n) (U : Field (doubleIndex n)) :
    jointCost β α V U=β*classicalAction α V U+
      (3/2:ℝ)*(∑l : Link 4 n,(1-‖mean U l‖))+
      ∑l : Link 4 n,remainder (α*β) ‖mean U l‖ := by
  have h:=jointCost_sub_classicalAction β α V U
  have he : (∑l : Link 4 n,radialRemainder (α*β) ‖mean U l‖)=
      (3/2:ℝ)*(∑l : Link 4 n,(1-‖mean U l‖))+
        ∑l : Link 4 n,remainder (α*β) ‖mean U l‖ := by
    simp only [remainder,sum_sub_distrib,←mul_sum]
    ring
  rw [he] at h
  linarith only [h]

/-- The coefficient of the actual path-variance interaction approaches
three halves with an explicit inverse-width error. -/
theorem pathVariance_coefficient_error {s : ℝ} (hs : 0<s) :
    |s*(1-radialMean s 1)-(3/2:ℝ)|≤64/s := by
  apply (le_div_iff₀ hs).mpr
  have he : (s*(1-radialMean s 1)-(3/2:ℝ))*s=
      -(s^2*(radialMean s 1-1)+3*s/2) := by ring
  calc
    _ = |(s*(1-radialMean s 1)-(3/2:ℝ))*s| := by rw [abs_mul,abs_of_pos hs]
    _ ≤ _ := by rw [he,abs_neg];exact radialMean_leading_error hs

/-- Retaining the local path-variance interaction improves the genuine
joint Hessian error to inverse width in a volume-independent curvature
norm. This is the joint cost, before any posterior variance is subtracted. -/
theorem corrected_joint_hessian_error {n : ℕ} (A : Link 4 (doubleIndex n) → Vector)
    (B : Link 4 n → Vector) {β α : ℝ} (hs : 0<α*β) :
    |deriv (deriv (fun t : ℝ=>jointCost β α
        (fun l=>expChart (t • B l)) (fun e=>expChart (t • A e)))) 0-
      β*quadraticAction α A B-(3/2:ℝ)*(∑l : Link 4 n,pathVariance A l)|≤
        (65536/(α*β))*(∑p : Plaquette 4 (doubleIndex n),‖WilsonMaxwellBlock.curl A p‖^2) := by
  rw [(actual_joint_hessian A B α β).deriv]
  have he : β*(∑p : Plaquette 4 (doubleIndex n),‖WilsonMaxwellBlock.curl A p‖^2)+
      (∑l : Link 4 n,((α*β)*‖B l-SU2WilsonAveragedLinearization.colorBlock A l‖^2+
        (α*β)*(1-radialMean (α*β) 1)*pathVariance A l))-
      β*quadraticAction α A B-(3/2:ℝ)*(∑l : Link 4 n,pathVariance A l)=
      ((α*β)*(1-radialMean (α*β) 1)-(3/2:ℝ))*(∑l : Link 4 n,pathVariance A l) := by
    unfold quadraticAction
    simp only [sum_add_distrib,←mul_sum]
    ring
  rw [he,abs_mul,abs_of_nonneg (sum_nonneg (fun l _=>pathVariance_nonneg A l))]
  have hp : 0≤∑l : Link 4 n,pathVariance A l := sum_nonneg (fun l _=>pathVariance_nonneg A l)
  have h1:=mul_le_mul_of_nonneg_right (pathVariance_coefficient_error hs) hp
  have h2:=mul_le_mul_of_nonneg_left (sum_pathVariance_le A)
    (show 0≤64/(α*β) by positivity)
  exact h1.trans (h2.trans_eq (by ring))

/-- The finite local physical curvature envelope uses the existing
at-most-256-plaquette neighborhood of the implementing ordered paths. -/
def neighborhoodAction {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n) : ℝ :=
  ∑p∈meanCurvatureNeighborhood l,SU2WilsonBlockIntegration.potential
    (holonomy (fun i=>U (linkAt p i)))

lemma neighborhoodAction_nonneg {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n) :
    0≤neighborhoodAction U l :=
  sum_nonneg (fun _ _=>(SU2WilsonBlockIntegration.potential_bounds _).1)

lemma normDefect_local {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n) :
    1-‖mean U l‖≤256*neighborhoodAction U l :=
  (norm_defect_le_meanDefect U l).trans (meanDefect_local_curvature_le U l)

/-- Nonlinear curvature-relative control of the actual extracted
normalizer interaction. Constants precede volume, center and width. -/
theorem remainder_local_curvature {n : ℕ} {s : ℝ} (hs : 0<s)
    (U : Field (doubleIndex n)) (l : Link 4 n) (hU : (1/2:ℝ)≤‖mean U l‖) :
    |remainder s ‖mean U l‖|≤(65536/s)*neighborhoodAction U l+
      196608*(neighborhoodAction U l)^2 := by
  have h:=remainder_regular hs hU (norm_mean_le U l)
  have hd : 0≤1-‖mean U l‖ := sub_nonneg.mpr (norm_mean_le U l)
  have hA:=normDefect_local U l
  have hq : (1-‖mean U l‖)^2≤65536*(neighborhoodAction U l)^2 := by
    calc
      _ ≤ (256*neighborhoodAction U l)^2 := pow_le_pow_left₀ hd hA 2
      _ = _ := by ring
  have hlin:=mul_le_mul_of_nonneg_left hA (show 0≤256/s by positivity)
  have he : (256/s)*(256*neighborhoodAction U l)=(65536/s)*neighborhoodAction U l := by ring
  rw [he] at hlin
  linarith only [h,hq,hlin]

/-- Gauge covariance of the implementing mean makes the extracted
interaction itself gauge invariant, before integration. -/
theorem remainder_gauge {n : ℕ} (s : ℝ) (g : Site 4 (doubleIndex n) → SU2)
    (U : Field (doubleIndex n)) (l : Link 4 n) :
    remainder s ‖mean (gaugeAct g U) l‖=remainder s ‖mean U l‖ := by
  rw [mean_gauge]
  simp only [norm_mul,norm_quaternion,mul_one,one_mul]

/-- No restriction on centers is hidden in the cost decomposition.
The loss at a bad center is kept as a separate explicit term. -/
theorem remainder_with_bad_center {s r : ℝ} (hs : 0<s) (hr : 0≤r) (hr1 : r≤1) :
    |remainder s r|≤(256/s)*(1-r)+3*(1-r)^2+
      (kernelCorrection s+(3/2:ℝ))*(if (1/2:ℝ)≤r then 0 else 1) := by
  by_cases hg : (1/2:ℝ)≤r
  · simpa only [ite_eq_left hg,mul_zero,add_zero] using remainder_regular hs hg hr1
  · have hR0:=radialRemainder_nonneg hs.le hr1
    have hZ : Real.log (radialZ s r)≤s*r := by
      simpa only [radialZ,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,norm_one,mul_one]
        using log_Z_le hs.le (r • (1:ℍ))
    change Real.log (Z s (r • (1:ℍ)))≤s*r at hZ
    have hR : radialRemainder s r≤kernelCorrection s := by
      unfold radialRemainder kernelCorrection radialZ
      simp only [one_smul]
      linarith only [hZ]
    have he : |remainder s r|≤kernelCorrection s+(3/2:ℝ) := by
      unfold remainder
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg hR0,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2),
        abs_of_nonneg (by linarith : 0≤1-r)]
      linarith only [hR,hr]
    simp only [ite_eq_right hg,mul_one]
    have hd0 : 0≤1-r := sub_nonneg.mpr hr1
    have hp : 0≤(256/s)*(1-r)+3*(1-r)^2 := by positivity
    linarith only [he,hp]

/-- The retained nonlinear interaction has exactly the path-variance
Hessian for arbitrary noncommuting fine-link Lie directions. -/
theorem normDefect_hessian {n : ℕ} (A : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    HasDerivAt (deriv (fun t : ℝ=>1-‖mean (fun e=>expChart (t • A e)) l‖))
      (pathVariance A l) 0 := by
  let P (ε : PathIndex) (t : ℝ) := quaternion (path (fun e=>expChart (t • A e)) l ε)
  have hP (ε : PathIndex) : ContDiff ℝ 2 (P ε) :=
    contDiff_path (fun t e=>expChart (t • A e)) (fun e=>contDiff_expChart (A e)) l ε
  have hunit (ε : PathIndex) (t : ℝ) : ‖P ε t‖=1 := norm_quaternion _
  have hzero (ε : PathIndex) : P ε 0=1 := quaternion_path_zero A l ε
  have hd : deriv (meanCurve P) 0=imaginary (SU2WilsonAveragedLinearization.colorBlock A l) := by
    rw [deriv_meanCurve P (fun ε=>(hP ε).differentiable (by norm_num))]
    simp only [P,deriv_path_expChart]
    exact (imaginary_colorBlock A l).symm
  have hn:=hasDerivAt_deriv_norm (contDiff_meanCurve P hP) (meanCurve_zero P hzero)
    (meanCurve_tangent_re P hP hunit hzero)
  rw [hd,norm_imaginary,meanCurve_accel_re P hP hunit hzero] at hn
  have hc : ‖SU2WilsonAveragedLinearization.colorBlock A l‖^2-
      squareMean (fun ε=>deriv (P ε) 0)=-pathVariance A l := by
    simp only [P,squareMean,deriv_path_expChart,norm_imaginary,pathVariance]
    ring
  rw [←sub_eq_add_neg] at hn
  rw [hc] at hn
  have hh:=hn.neg
  convert! hh using 1
  · simp only [deriv_const_sub']
    rfl
  · exact (neg_neg _).symm

private lemma integral_remainder {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (r : X → ℝ) (hr : Continuous r) (hr0 : ∀x,0≤r x) (hr1 : ∀x,r x≤1)
    {s : ℝ} (hs : 0<s) :
    (∫x,|remainder s (r x)| ∂μ)≤(256/s)*(∫x,1-r x ∂μ)+
      3*(∫x,(1-r x)^2 ∂μ)+(kernelCorrection s+(3/2:ℝ))*μ.real {x|r x<(1/2:ℝ)} := by
  let b : X → ℝ := Set.indicator {x|r x<(1/2:ℝ)} (fun _=>1)
  have hbad : MeasurableSet {x|r x<(1/2:ℝ)} := measurableSet_lt hr.measurable measurable_const
  have hbi : Integrable b μ := (integrable_const (μ:=μ) (1:ℝ)).indicator hbad
  have hbe : (∫x,b x ∂μ)=μ.real {x|r x<(1/2:ℝ)} := by
    simpa only [b,smul_eq_mul,mul_one] using
      integral_indicator_const (μ:=μ) (s:={x|r x<(1/2:ℝ)}) (1:ℝ) hbad
  have hd : Integrable (fun x=>(1:ℝ)-r x) μ :=
    IntegralKernel.integrable_continuous_fun μ (continuous_const.sub hr)
  have hd2 : Integrable (fun x=>((1:ℝ)-r x)^2) μ :=
    IntegralKernel.integrable_continuous_fun μ ((continuous_const.sub hr).pow 2)
  have he := IntegralKernel.integrable_continuous_fun μ ((continuous_remainder s).comp hr).abs
  have hi := (hd.const_mul (256/s)).add (hd2.const_mul 3)
  have hpoint (x : X) : |remainder s (r x)|≤(256/s)*(1-r x)+3*(1-r x)^2+
      (kernelCorrection s+(3/2:ℝ))*b x := by
    have hh:=remainder_with_bad_center hs (hr0 x) (hr1 x)
    have hb : (if (1/2:ℝ)≤r x then (0:ℝ) else 1)=b x := by
      by_cases hg : (1/2:ℝ)≤r x
      · simp only [b,Set.indicator,Set.mem_ofPred_eq,hg,not_lt.mpr hg,ite_true,ite_false]
      · simp only [b,Set.indicator,Set.mem_ofPred_eq,hg,lt_of_not_ge hg,ite_true,ite_false]
    rw [hb] at hh
    exact hh
  have hh:=integral_mono he (hi.add (hbi.const_mul (kernelCorrection s+(3/2:ℝ)))) hpoint
  simp only [Pi.add_apply,Function.comp_apply] at hh
  rw [integral_add (f:=fun x=>(256/s)*(1-r x)+3*(1-r x)^2)
    (g:=fun x=>(kernelCorrection s+(3/2:ℝ))*b x)
    hi (hbi.const_mul (kernelCorrection s+(3/2:ℝ))),
    integral_add (hd.const_mul (256/s)) (hd2.const_mul 3),
    integral_const_mul,integral_const_mul,integral_const_mul,hbe] at hh
  exact hh

/-- An unconditioned estimate under the actual fixed-retained full-history
posterior. The first two defect moments and the bad-center probability
remain in this same law; this theorem supplies no bound on those inputs. -/
theorem history_remainder (n j : ℕ) (β α : ℝ) (hs : 0<α*β) (V : Field n) (l : Link 4 n) :
    (∫h,|remainder (α*β) ‖mean (coarsestField n j h) l‖| ∂historyLaw n j β α V)≤
      (256/(α*β))*(∫h,1-‖mean (coarsestField n j h) l‖ ∂historyLaw n j β α V)+
      3*(∫h,(1-‖mean (coarsestField n j h) l‖)^2 ∂historyLaw n j β α V)+
      (kernelCorrection (α*β)+(3/2:ℝ))*(historyLaw n j β α V).real
        {h|‖mean (coarsestField n j h) l‖<(1/2:ℝ)} := by
  exact integral_remainder (historyLaw n j β α V)
    (fun h=>‖mean (coarsestField n j h) l‖) (by fun_prop)
    (fun h=>norm_nonneg _) (fun h=>norm_mean_le _ _) hs

/-- The nonlinear local estimate includes every center, with an explicit
bad-center contribution and no condition on the exterior fine field. -/
theorem remainder_local_curvature_with_bad {n : ℕ} {s : ℝ} (hs : 0<s)
    (U : Field (doubleIndex n)) (l : Link 4 n) :
    |remainder s ‖mean U l‖|≤(65536/s)*neighborhoodAction U l+
      196608*(neighborhoodAction U l)^2+
      (kernelCorrection s+(3/2:ℝ))*(if (1/2:ℝ)≤‖mean U l‖ then 0 else 1) := by
  have h:=remainder_with_bad_center hs (norm_nonneg (mean U l)) (norm_mean_le U l)
  have hd : 0≤1-‖mean U l‖ := sub_nonneg.mpr (norm_mean_le U l)
  have hA:=normDefect_local U l
  have hq : (1-‖mean U l‖)^2≤65536*(neighborhoodAction U l)^2 := by
    calc
      _ ≤ (256*neighborhoodAction U l)^2 := pow_le_pow_left₀ hd hA 2
      _ = _ := by ring
  have hlin:=mul_le_mul_of_nonneg_left hA (show 0≤256/s by positivity)
  have he : (256/s)*(256*neighborhoodAction U l)=(65536/s)*neighborhoodAction U l := by ring
  rw [he] at hlin
  linarith only [h,hq,hlin]

/-- Arbitrary spatial weights and selected sets retain the same local
constants. No whole-volume small-field event is needed. -/
theorem weighted_remainder_curvature {n : ℕ} {s : ℝ} (hs : 0<s)
    (U : Field (doubleIndex n)) (S : Finset (Link 4 n)) (w : Link 4 n → ℝ)
    (hw : ∀l∈S,0≤w l) :
    (∑l∈S,w l*|remainder s ‖mean U l‖|)≤
      ∑l∈S,w l*((65536/s)*neighborhoodAction U l+
        196608*(neighborhoodAction U l)^2+
        (kernelCorrection s+(3/2:ℝ))*(if (1/2:ℝ)≤‖mean U l‖ then 0 else 1)) :=
  sum_le_sum (fun l hl=>mul_le_mul_of_nonneg_left
    (remainder_local_curvature_with_bad hs U l) (hw l hl))

/-- At the fixed calibration s=4*beta, the beta-normalized joint Hessian
remainder is inverse-beta squared after the leading local interaction is
retained. This is not a generated free-energy Hessian estimate. -/
theorem calibrated_corrected_joint_hessian_error {n : ℕ}
    (A : Link 4 (doubleIndex n) → Vector) (B : Link 4 n → Vector)
    {β : ℝ} (hβ : 0<β) :
    |deriv (deriv (fun t : ℝ=>jointCost β 4
        (fun l=>expChart (t • B l)) (fun e=>expChart (t • A e)))) 0/β-
      quadraticAction 4 A B-(3/(2*β))*(∑l : Link 4 n,pathVariance A l)|≤
        (16384/β^2)*(∑p : Plaquette 4 (doubleIndex n),‖WilsonMaxwellBlock.curl A p‖^2) := by
  let D : ℝ:=deriv (deriv (fun t : ℝ=>jointCost β 4
    (fun l=>expChart (t • B l)) (fun e=>expChart (t • A e)))) 0
  have h:=corrected_joint_hessian_error A B (α:=4) (β:=β) (by positivity)
  have he : D/β-quadraticAction 4 A B-(3/(2*β))*(∑l : Link 4 n,pathVariance A l)=
      (D-β*quadraticAction 4 A B-(3/2:ℝ)*(∑l : Link 4 n,pathVariance A l))/β := by
    field_simp
  change |D/β-quadraticAction 4 A B-(3/(2*β))*(∑l : Link 4 n,pathVariance A l)|≤_
  rw [he,abs_div,abs_of_pos hβ]
  have hh:=(div_le_div_iff_of_pos_right hβ).mpr h
  exact hh.trans_eq (by field_simp;ring)

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerExtraction
