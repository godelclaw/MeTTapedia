import Mettapedia.QuantumTheory.YangMills.WilsonFlatGaussianSources
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRelativeEntropy
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedMarginalCurvature
import Mettapedia.ProbabilityTheory.ConditionalMoments
import Mettapedia.Analysis.SecondDerivative

/-!
# Schur compensation under the actual normalized Wilson Haar law

A retained-field variation can be accompanied by left translation of every
independent SU(2) noise. Product Haar invariance preserves the exact generated
partition, including all field-dependent kernel normalizers. No restriction
to a small chart or replacement by a Gaussian measure is made in this identity.

Choose a minimizing lift of the complete flat Gaussian row map. Its translated
quadratic has zero retained score at parameter zero for every fluctuation.
The actual generated free-energy curvature is therefore twice beta times
the Gaussian Schur cost, plus the actual mean nonlinear contact, minus the
actual variance of the nonlinear score. All terms use one unchanged full
Haar-coordinate posterior. Its density and normalization are identified.

At a flat background and zero noise, the nonlinear score vanishes and the
normalizer contact is nonnegative, with upper bound `2^22` times the mass
of the history shift. For noises of norm at most `r <= 1/66`, the translated
contact error is at most `2^24 * (1+alpha) * beta * r` times boundary plus
history-shift mass, plus `2^22` times history-shift mass. These coefficients
precede volume and finite depth; the complete history mass remains explicit.
The prior index `j` denotes `j+1` primitive eliminations with common alpha.

The local contact estimate does not bound its full-law expectation, the
nonlinear score variance, curved/spatial remainders or connected bad-region
interfaces. In particular it does not prove a positive finite-beta marginal
reserve or a repeatable nonlinear RG step. Current-step Gaussian shift mass
is bounded separately in `WilsonFlatGaussianSources.exists_currentShift`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Quaternion InnerProductSpace Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonHaarSchurResponse
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedFixedRoot SU2WilsonAveragedHaarHistory SU2WilsonAveragedLaplace
open SU2WilsonAveragedRelativeEntropy SU2WilsonAveragedStein SU2WilsonAveragedHessian
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedNormalizer
open SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedHaarQuadratic SU2WilsonAveragedPaths
open WilsonFlatKineticComparison WilsonFlatKineticElimination
open Mettapedia.Analysis.HilbertQuadraticElimination

abbrev CoarseTangent (n : ℕ) := Link 4 n→Vector

def coarseRay (n : ℕ) (V : Field n) (A : CoarseTangent n) (t : ℝ) : Field n :=
  leftVariation V (fun e=>imaginary (A e)) t

def shift (n j : ℕ) (m : HistoryTangent n j) (t : ℝ) : NoiseConfig n j :=
  fun i=>expChart (t • m i)

lemma shift_zero (n j : ℕ) (m : HistoryTangent n j) : shift n j m 0=1 := by
  funext i
  simp only [shift,zero_smul,expChart_zero,Pi.one_apply]

/-- The actual normalized full-history cost after an independent product-Haar left translation. -/
def cost (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n) (m : HistoryTangent n j)
    (p : ℝ × HistoryTangent n j) : ℝ :=
  historyCost n j β α (coarseRay n V A p.1,
    fixedRootMap n j V (shift n j m p.1*(fun i=>expChart (p.2 i))))

lemma cost_zero (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m b : HistoryTangent n j) :
    cost n j β α V A m (0,b)=historyCost n j β α (V,fixedChart n j V b) := by
  simp only [cost,coarseRay,leftVariation_zero,shift_zero,one_mul,fixedChart]

lemma contDiff_cost (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) : ContDiff ℝ 2 (cost n j β α V A m) := by
  apply contDiff_fixedReferenceCost n β α V j
  · intro e
    simpa only [coarseRay,leftVariation,quaternion_mul,vectorL_imaginary,Function.comp_def] using
      ((contDiff_quaternion_expChart.comp (by fun_prop : ContDiff ℝ ω
        (fun p : ℝ × HistoryTangent n j=>p.1 • A e))).mul contDiff_const)
  intro i
  simpa only [shift,Pi.mul_apply,quaternion_mul,Function.comp_def] using
    ((contDiff_quaternion_expChart.comp (by fun_prop : ContDiff ℝ ω
      (fun p : ℝ × HistoryTangent n j=>p.1 • m i))).mul
        (contDiff_quaternion_expChart.comp (by fun_prop : ContDiff ℝ ω
          (fun p : ℝ × HistoryTangent n j=>p.2 i))))

lemma integral_shift (n j : ℕ) (m : HistoryTangent n j) (t : ℝ)
    (f : NoiseConfig n j→ℝ) : (∫u : NoiseConfig n j,f (shift n j m t*u))=∫u : NoiseConfig n j,f u :=
  integral_mul_left_eq_self f (shift n j m t)

lemma integral_pi_exp (n j : ℕ) (f : NoiseConfig n j→ℝ) (hf : Continuous f) :
    (∫a : HistoryTangent n j,f (fun i=>expChart (a i)) ∂Measure.pi (fun _=>logHaar))=
      ∫u : NoiseConfig n j,f u := by
  rw [integral_pi_logHaar]
  exact (SU2HaarLaplace.integral_chart f hf.aestronglyMeasurable).symm

/-- Exact partition invariance for every translation, including zero path means and all normalizers. -/
lemma partition_eq (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) (t : ℝ) :
    (∫b,Real.exp (-cost n j β α V A m (t,b)) ∂Measure.pi (fun _=>logHaar))=
      relativeDensity n j β α (coarseRay n V A t) := by
  let f : NoiseConfig n j→ℝ:=fun u=>Real.exp
    (-historyCost n j β α (coarseRay n V A t,fixedRootMap n j V (shift n j m t*u)))
  have hc : Continuous f := by
    exact Real.continuous_exp.comp (((historyCost n j β α).continuous.comp
      (continuous_const.prodMk ((continuous_fixedRootMap n V j).comp
        (continuous_const.mul continuous_id)))).neg)
  change (∫b,f (fun i=>expChart (b i)) ∂Measure.pi (fun _=>logHaar))=_
  rw [integral_pi_exp n j f hc]
  unfold f
  rw [integral_mul_left_eq_self (fun u : NoiseConfig n j=>Real.exp
    (-historyCost n j β α (coarseRay n V A t,fixedRootMap n j V u))) (shift n j m t)]
  exact (SU2WilsonAveragedMarginalCurvature.relativeDensity_eq_referenceIntegral
    n j β α (coarseRay n V A t) V).symm

/-- The full independent Haar-coordinate posterior at the retained background. No small-chart conditioning. -/
def law (n j : ℕ) (β α : ℝ) (V : Field n) : Measure (HistoryTangent n j) :=
  (Measure.pi (fun _ : NoiseIndex n j=>logHaar)).tilted
    (fun b=>-historyCost n j β α (V,fixedChart n j V b))

lemma law_probability (n j : ℕ) (β α : ℝ) (V : Field n) : IsProbabilityMeasure (law n j β α V) := by
  apply isProbabilityMeasure_tilted
  have hs := Measure.restrict_eq_self_of_ae_mem (pi_logHaar_ae_closedBall (ι:=NoiseIndex n j))
  rw [←hs]
  have hh := contDiff_cost n j β α V (0 : CoarseTangent n) (0 : HistoryTangent n j)
  have hc : Continuous (fun b : HistoryTangent n j=>Real.exp
      (-historyCost n j β α (V,fixedChart n j V b))) := by
    have hp : Continuous (fun b : HistoryTangent n j=>((0:ℝ),b)) := continuous_const.prodMk continuous_id
    simpa only [Function.comp_def,Pi.neg_apply,cost_zero] using (hh.continuous.comp hp).neg.rexp
  exact hc.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : HistoryTangent n j) Real.pi)

lemma cost_law_eq (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) :
    (Measure.pi (fun _ : NoiseIndex n j=>logHaar)).tilted
      (fun b=>-cost n j β α V A m (0,b))=law n j β α V := by
  simp only [cost_zero,law]


lemma law_memLp (n j : ℕ) (β α : ℝ) (V : Field n)
    (f : HistoryTangent n j→ℝ) (hf : Continuous f) : MemLp f 2 (law n j β α V) := by
  have hs := Measure.restrict_eq_self_of_ae_mem (pi_logHaar_ae_closedBall (ι:=NoiseIndex n j))
  simpa only [hs,law] using Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact
    (Measure.pi (fun _ : NoiseIndex n j=>logHaar))
    (fun b=>-historyCost n j β α (V,fixedChart n j V b)) f hf
    (isCompact_closedBall (0 : HistoryTangent n j) Real.pi) 2

def score (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n) (m b : HistoryTangent n j) : ℝ :=
  fderiv ℝ (cost n j β α V A m) (0,b) (1,0)

def contact (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n) (m b : HistoryTangent n j) : ℝ :=
  fderiv ℝ (fderiv ℝ (cost n j β α V A m)) (0,b) (1,0) (1,0)

lemma score_continuous (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) : Continuous (score n j β α V A m) := by
  have hh := (contDiff_cost n j β α V A m).continuous_fderiv (by norm_num)
  unfold score
  fun_prop

lemma contact_continuous (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) : Continuous (contact n j β α V A m) := by
  have hh := ((contDiff_cost n j β α V A m).fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).continuous_fderiv (by norm_num)
  unfold contact
  fun_prop

def freeEnergyRay (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n) (t : ℝ) : ℝ :=
  -Real.log (relativeDensity n j β α (coarseRay n V A t))

lemma freeEnergyRay_contDiff (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n) :
    ContDiff ℝ 2 (freeEnergyRay n j β α V A) := by
  let ν : Measure (HistoryTangent n j) := Measure.pi (fun _ : NoiseIndex n j=>logHaar)
  let : MeasureSpace (HistoryTangent n j) := {toMeasurableSpace:=inferInstance,volume:=ν}
  let : IsFiniteMeasure (volume : Measure (HistoryTangent n j)) := by change IsFiniteMeasure ν;infer_instance
  let : IsLocallyFiniteMeasure (volume : Measure (HistoryTangent n j)) :=
    IsFiniteMeasure.toIsLocallyFiniteMeasure _
  have hs : ν.restrict (Metric.closedBall (0 : HistoryTangent n j) Real.pi)=ν :=
    Measure.restrict_eq_self_of_ae_mem pi_logHaar_ae_closedBall
  have he : freeEnergyRay n j β α V A=fun t=>-Real.log
      (∫b in Metric.closedBall (0 : HistoryTangent n j) Real.pi,Real.exp
        (-cost n j β α V A (0 : HistoryTangent n j) (t,b))) := by
    funext t
    change _= -Real.log (∫b,Real.exp (-cost n j β α V A 0 (t,b)) ∂ν.restrict _)
    rw [hs,partition_eq]
    rfl
  rw [he]
  apply ContDiff.neg
  apply ContDiff.log
  · exact Mettapedia.ProbabilityTheory.LogConcave.contDiff_two_integral_compact _
      (contDiff_cost n j β α V A 0).neg.exp (isCompact_closedBall _ _)
  intro t
  change (∫b,Real.exp (-cost n j β α V A 0 (t,b)) ∂ν.restrict _)≠0
  rw [hs,partition_eq]
  exact (relativeDensity_pos n j β α _).ne'

/-- Actual signed marginal curvature under the unchanged full posterior. -/
lemma hessian_actual (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) :
    fderiv ℝ (fderiv ℝ (freeEnergyRay n j β α V A)) 0 1 1=
      (∫b,contact n j β α V A m b ∂law n j β α V)-
        _root_.ProbabilityTheory.covariance (score n j β α V A m) (score n j β α V A m)
          (law n j β α V) := by
  let ν : Measure (HistoryTangent n j) := Measure.pi (fun _ : NoiseIndex n j=>logHaar)
  let : MeasureSpace (HistoryTangent n j) := {toMeasurableSpace:=inferInstance,volume:=ν}
  let : IsFiniteMeasure (volume : Measure (HistoryTangent n j)) := by change IsFiniteMeasure ν;infer_instance
  let : IsLocallyFiniteMeasure (volume : Measure (HistoryTangent n j)) :=
    IsFiniteMeasure.toIsLocallyFiniteMeasure _
  have hs : ν.restrict (Metric.closedBall (0 : HistoryTangent n j) Real.pi)=ν :=
    Measure.restrict_eq_self_of_ae_mem pi_logHaar_ae_closedBall
  have hpos (t : ℝ) : 0<∫b in Metric.closedBall (0 : HistoryTangent n j) Real.pi,
      Real.exp (-cost n j β α V A m (t,b)) := by
    change 0<∫b,Real.exp (-cost n j β α V A m (t,b)) ∂ν.restrict _
    rw [hs,partition_eq]
    exact relativeDensity_pos n j β α _
  have hc := Mettapedia.ProbabilityTheory.LogConcave.covariance_score_eq_hessian_sub_marginal
    (cost n j β α V A m) (contDiff_cost n j β α V A m)
    (isCompact_closedBall (0 : HistoryTangent n j) Real.pi) hpos (0:ℝ) 1 1
  have he : (fun t=>-Real.log (∫b,Real.exp (-cost n j β α V A m (t,b)) ∂ν))=
      freeEnergyRay n j β α V A := by
    funext t
    rw [partition_eq]
    rfl
  simp only [show (volume : Measure (HistoryTangent n j))=ν from rfl,hs,he] at hc
  change _=(∫b,contact n j β α V A m b ∂ν.tilted
    (fun b=>-cost n j β α V A m (0,b)))-_ at hc
  dsimp only [ν] at hc
  rw [cost_law_eq] at hc

  change _root_.ProbabilityTheory.covariance (score n j β α V A m) (score n j β α V A m)
    (law n j β α V)=(∫b,contact n j β α V A m b ∂law n j β α V)-
      fderiv ℝ (fderiv ℝ (freeEnergyRay n j β α V A)) 0 1 1 at hc
  linarith only [hc]

lemma deriv2_actual (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) :
    deriv (deriv (freeEnergyRay n j β α V A)) 0=
      (∫b,contact n j β α V A m b ∂law n j β α V)-
        _root_.ProbabilityTheory.covariance (score n j β α V A m) (score n j β α V A m)
          (law n j β α V) := by
  have h := deriv2_ray (freeEnergyRay_contDiff n j β α V A) 0 1 0
  simp only [smul_eq_mul,mul_one,zero_add,add_zero] at h
  exact h.trans (hessian_actual n j β α V A m)


/-! ## Removal of the complete leading quadratic score -/

abbrev StationaryLift (n j : ℕ) (α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) : Prop :=
  noiseRows n j α V m= -(noiseRows n j α V).range.starProjection (retainedRows n j α V A)

lemma exists_stationaryLift (n j : ℕ) (α : ℝ) (V : Field n) (A : CoarseTangent n) :
    ∃m,StationaryLift n j α V A m := exists_shift _ _

lemma stationary_row_norm (n j : ℕ) (α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) (hm : StationaryLift n j α V A m) :
    ‖rowL n j α V (A,m)‖^2=2*generatedQuadratic n j α V A := by
  have h := cost_split (noiseRows n j α V) (retainedRows n j α V A) m hm m
  simp only [sub_self,map_zero,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero] at h
  rw [rowL_split,h,generatedQuadratic]
  ring

def quadratic (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) (p : ℝ × HistoryTangent n j) : ℝ :=
  (β/2)*‖rowL n j α V (p.1 • A,p.2+p.1 • m)‖^2

lemma quadratic_normalForm (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) (hm : StationaryLift n j α V A m) (p : ℝ × HistoryTangent n j) :
    quadratic n j β α V A m p=(β/2)*‖noiseRows n j α V p.2‖^2+
      β*(p.1^2)*generatedQuadratic n j α V A := by
  rw [quadratic,rowL_split,map_smul]
  rw [Mettapedia.Analysis.HilbertQuadraticElimination.compensated_cost _ _ m hm]
  unfold generatedQuadratic
  ring

lemma contDiff_quadratic (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) : ContDiff ℝ 2 (quadratic n j β α V A m) := by
  unfold quadratic
  apply contDiff_const.mul
  apply (contDiff_norm_sq ℝ).comp
  exact ((rowL n j α V).toContinuousLinearMap.contDiff).comp (by fun_prop)

/-- Actual translated cost minus the complete Gaussian row cost; no auxiliary measure is inserted. -/
def remainder (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) : ℝ × HistoryTangent n j→ℝ :=
  cost n j β α V A m-quadratic n j β α V A m

lemma contDiff_remainder (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) : ContDiff ℝ 2 (remainder n j β α V A m) :=
  (contDiff_cost n j β α V A m).sub (contDiff_quadratic n j β α V A m)

lemma quadratic_first_zero (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) (hm : StationaryLift n j α V A m) (b : HistoryTangent n j) :
    fderiv ℝ (quadratic n j β α V A m) (0,b) (1,0)=0 := by
  have hd := deriv_ray ((contDiff_quadratic n j β α V A m).differentiable (by norm_num))
    ((0:ℝ),b) ((1:ℝ),0) 0
  simp only [zero_smul,add_zero] at hd
  rw [←hd]
  have he : (fun t : ℝ=>quadratic n j β α V A m (((0:ℝ),b)+t • ((1:ℝ),0)))=
      fun t=>(β/2)*‖noiseRows n j α V b‖^2+β*(t^2)*generatedQuadratic n j α V A := by
    funext t
    rw [quadratic_normalForm n j β α V A m hm]
    simp
  rw [he]
  simp

lemma quadratic_second (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) (hm : StationaryLift n j α V A m) (b : HistoryTangent n j) :
    fderiv ℝ (fderiv ℝ (quadratic n j β α V A m)) (0,b) (1,0) (1,0)=
      2*β*generatedQuadratic n j α V A := by
  have hd := deriv2_ray (contDiff_quadratic n j β α V A m) ((0:ℝ),b) ((1:ℝ),0) 0
  simp only [zero_smul,add_zero] at hd
  rw [←hd]
  have he : (fun t : ℝ=>quadratic n j β α V A m (((0:ℝ),b)+t • ((1:ℝ),0)))=
      fun t=>(β/2)*‖noiseRows n j α V b‖^2+β*(t^2)*generatedQuadratic n j α V A := by
    funext t
    rw [quadratic_normalForm n j β α V A m hm]
    simp
  rw [he]
  have he' : deriv (fun t : ℝ=>(β/2)*‖noiseRows n j α V b‖^2+β*(t^2)*generatedQuadratic n j α V A)=
      fun t=>2*β*t*generatedQuadratic n j α V A := by
    funext t
    have hh := (((hasDerivAt_id t).pow 2).const_mul β).mul_const (generatedQuadratic n j α V A)
    exact (hh.const_add ((β/2)*‖noiseRows n j α V b‖^2)).deriv.trans (by
      simp only [id_eq,Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one]
      ring)
  rw [he']
  simp

def remainderScore (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m b : HistoryTangent n j) : ℝ :=
  fderiv ℝ (remainder n j β α V A m) (0,b) (1,0)

def remainderContact (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m b : HistoryTangent n j) : ℝ :=
  fderiv ℝ (fderiv ℝ (remainder n j β α V A m)) (0,b) (1,0) (1,0)

lemma score_eq_remainder (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) (hm : StationaryLift n j α V A m) (b : HistoryTangent n j) :
    score n j β α V A m b=remainderScore n j β α V A m b := by
  unfold remainderScore remainder score
  rw [fderiv_sub ((contDiff_cost n j β α V A m).differentiable (by norm_num) _)
    ((contDiff_quadratic n j β α V A m).differentiable (by norm_num) _)]
  rw [sub_apply,quadratic_first_zero n j β α V A m hm,sub_zero]

lemma contact_eq_remainder (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) (hm : StationaryLift n j α V A m) (b : HistoryTangent n j) :
    contact n j β α V A m b=2*β*generatedQuadratic n j α V A+remainderContact n j β α V A m b := by
  have he : fderiv ℝ (remainder n j β α V A m)=
      fderiv ℝ (cost n j β α V A m)-fderiv ℝ (quadratic n j β α V A m) := by
    funext p
    exact fderiv_fun_sub ((contDiff_cost n j β α V A m).differentiable (by norm_num) p)
      ((contDiff_quadratic n j β α V A m).differentiable (by norm_num) p)
  unfold remainderContact
  rw [he,fderiv_sub
    (((contDiff_cost n j β α V A m).fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiable (by norm_num) _)
    (((contDiff_quadratic n j β α V A m).fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiable (by norm_num) _)]
  simp only [sub_apply,quadratic_second n j β α V A m hm]
  unfold contact
  ring


lemma remainderScore_continuous (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) : Continuous (remainderScore n j β α V A m) := by
  have hh := (contDiff_remainder n j β α V A m).continuous_fderiv (by norm_num)
  unfold remainderScore
  fun_prop

lemma remainderContact_continuous (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) : Continuous (remainderContact n j β α V A m) := by
  have hh := ((contDiff_remainder n j β α V A m).fderiv_right
    (by norm_num : (1:ℕ∞ω)+1≤2)).continuous_fderiv (by norm_num)
  unfold remainderContact
  fun_prop

/-- Exact cancellation of the leading quadratic score under the actual law. -/
lemma curvature_schur_identity (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) (hm : StationaryLift n j α V A m) :
    deriv (deriv (freeEnergyRay n j β α V A)) 0=
      2*β*generatedQuadratic n j α V A+
        (∫b,remainderContact n j β α V A m b ∂law n j β α V)-
      _root_.ProbabilityTheory.covariance (remainderScore n j β α V A m)
        (remainderScore n j β α V A m) (law n j β α V) := by
  let : IsProbabilityMeasure (law n j β α V) := law_probability n j β α V
  have hs : score n j β α V A m=remainderScore n j β α V A m :=
    funext (score_eq_remainder n j β α V A m hm)
  have hc : contact n j β α V A m=fun b=>2*β*generatedQuadratic n j α V A+
      remainderContact n j β α V A m b := funext (contact_eq_remainder n j β α V A m hm)
  rw [deriv2_actual n j β α V A m,hs,hc]
  rw [integral_add (integrable_const _) ((law_memLp n j β α V _
    (remainderContact_continuous n j β α V A m)).integrable (by norm_num))]
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]

/-- An actual-law lower bound with the nonlinear contact and score moments left explicit. -/
lemma curvature_schur_lower {α β : ℝ} (hα : 4≤α) (hβ : 0≤β) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (A : CoarseTangent n) (m : HistoryTangent n j) (hm : StationaryLift n j α V A m) :
    (β/9)*fieldEnergy V (fun e=>imaginary (A e))-
      (∫b,|remainderContact n j β α V A m b| ∂law n j β α V)-
      (∫b,(remainderScore n j β α V A m b)^2 ∂law n j β α V)≤
        deriv (deriv (freeEnergyRay n j β α V A)) 0 := by
  let : IsProbabilityMeasure (law n j β α V) := law_probability n j β α V
  have hg := mul_le_mul_of_nonneg_left (generatedQuadratic_lower_four hα n j V hV A) hβ
  have hr := law_memLp n j β α V _ (remainderContact_continuous n j β α V A m)
  have ha := law_memLp n j β α V _ (remainderContact_continuous n j β α V A m).abs
  have hc := integral_mono (ha.integrable (by norm_num)).neg (hr.integrable (by norm_num))
    (fun b=>neg_abs_le (remainderContact n j β α V A m b))
  simp only [Pi.neg_apply] at hc
  rw [integral_neg] at hc
  have hs := law_memLp n j β α V _ (remainderScore_continuous n j β α V A m)
  have hv : _root_.ProbabilityTheory.covariance (remainderScore n j β α V A m)
      (remainderScore n j β α V A m) (law n j β α V)≤
      ∫b,(remainderScore n j β α V A m b)^2 ∂law n j β α V := by
    rw [_root_.ProbabilityTheory.covariance_eq_sub hs hs]
    simpa only [Pi.mul_apply,pow_two] using sub_le_self
      (∫b,remainderScore n j β α V A m b*remainderScore n j β α V A m b ∂law n j β α V)
      (mul_self_nonneg (∫b,remainderScore n j β α V A m b ∂law n j β α V))
  rw [curvature_schur_identity n j β α V A m hm]
  linarith only [hg,hc,hv]


def classicalRay (n j : ℕ) (α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) (t : ℝ) : ℝ :=
  historyAction n j α (coarseRay n V A t,fixedRay n j V m t)

def normalizerRay (n j : ℕ) (s : ℝ) (V : Field n) (m : HistoryTangent n j) (t : ℝ) : ℝ :=
  historyNormalizerRemainder n s j (fixedRay n j V m t)

lemma cost_at_zero_noise (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) (t : ℝ) :
    cost n j β α V A m (t,0)=β*classicalRay n j α V A m t+
      normalizerRay n j (α*β) V m t := by
  have he : fixedRootMap n j V (shift n j m t*(fun i=>expChart ((0 : HistoryTangent n j) i)))=
      fixedRay n j V m t := by
    simp only [Pi.zero_apply,expChart_zero,show (fun _ : NoiseIndex n j=>(1:SU2))=1 from rfl,mul_one]
    rfl
  unfold cost
  rw [he]
  have h := historyCost_sub_classical_eq_remainder n β α j (coarseRay n V A t) (fixedRay n j V m t)
  change _-β*classicalRay n j α V A m t=normalizerRay n j (α*β) V m t at h
  linarith only [h]

lemma classicalRay_regular (n j : ℕ) (α : ℝ) (V : Field n) (A : CoarseTangent n)
    (m : HistoryTangent n j) : ContDiffAt ℝ 2 (classicalRay n j α V A m) 0 := by
  have hh := aligned_coarse_change n j (fun _=>V) (coarseRay n V A)
    (fixedRay n j V m) (by rw [coarseRay,leftVariation_zero]) (aligned_fixedRay n j V m)
  exact (contDiffAt_action (fun t=>finestField n j (fixedRay n j V m t))
    (fun e=>(contDiff_finest_fixedRay n j V m e).contDiffAt)).add
    (contDiffAt_const.mul (contDiffAt_historyPenalty_of_alignedCurve n j
      (coarseRay n V A) (fixedRay n j V m) (contDiff_leftVariation _ _) hh))

lemma normalizerRay_regular (n j : ℕ) (s : ℝ) (V : Field n) (m : HistoryTangent n j) :
    ContDiffAt ℝ 2 (normalizerRay n j s V m) 0 := by
  have hh := relative_fixedChart_ray n j V 0 m (r:=0) (by norm_num) (by norm_num)
    (fun i=>by simp)
  have hc := hh.wellCentered (by norm_num) (by norm_num)
    (fun _=>V) (aligned_fixedRay n j V m)
  have hf : (fun t : ℝ=>fixedChart n j V (0+t • m))=fixedRay n j V m := by
    funext t
    simp only [zero_add,fixedRay]
  simp only [zero_add] at hc
  exact contDiffAt_historyNormalizerRemainder n s j _ (by simpa only [hf] using hh.smooth_left) hc

lemma normalizerRay_second_bound (n j : ℕ) {s : ℝ} (hs : 0≤s)
    (V : Field n) (m : HistoryTangent n j) :
    |deriv (deriv (normalizerRay n j s V m)) 0|≤4194304*SU2HaarLaplace.coordinateMass m := by
  have hh := relative_fixedChart_ray n j V 0 m (r:=0) (by norm_num) (by norm_num)
    (fun i=>by simp)
  have hc := hh.wellCentered (by norm_num) (by norm_num)
    (fun _=>V) (aligned_fixedRay n j V m)
  have hm := hh.jetMass_le
  rw [fixedAmplitudes_three_mass] at hm
  have hr := historyNormalizerRemainder_second_bound n hs j _ hh.smooth_left hc
  have hmass : 0≤SU2HaarLaplace.coordinateMass m := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have he : (fun t : ℝ=>historyNormalizerRemainder n s j (fixedChart n j V (0+t • m)))=
      normalizerRay n j s V m := by funext t; simp only [zero_add,normalizerRay,fixedRay]
  rw [he] at hr
  exact hr.trans (by linarith only [hm,hmass])

lemma normalizer_nonneg (n : ℕ) {s : ℝ} (hs : 0≤s) :
    ∀j (h : History n j),0≤historyNormalizerRemainder n s j h := by
  intro j
  induction j with
  | zero=>intro h; exact Finset.sum_nonneg (fun l _=>radialRemainder_nonneg hs (norm_mean_le h l))
  | succ j ih=>
    intro h
    exact add_nonneg (Finset.sum_nonneg (fun l _=>radialRemainder_nonneg hs (norm_mean_le h.1 l))) (ih h.2)

lemma normalizerRay_zero (n j : ℕ) {α β : ℝ} (hs : 0≤α*β) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (m : HistoryTangent n j) :
    normalizerRay n j (α*β) V m 0=0 := by
  have hh := relative_fixedChart_ray n j V 0 m (r:=0) (by norm_num) (by norm_num)
    (fun i=>by simp)
  have hc := hh.wellCentered (by norm_num) (by norm_num)
    (fun _=>V) (aligned_fixedRay n j V m)
  simp only [zero_smul,add_zero,fixedChart_zero] at hc
  have he := historyCost_error n hs j V _ hc
  rw [historyCost_sub_classical_eq_remainder,historyCurvatureSum_one_zero n j V hV,mul_zero] at he
  simpa only [normalizerRay,fixedRay,zero_smul,fixedChart_zero] using le_antisymm he.2 he.1

lemma normalizerRay_second_nonneg (n j : ℕ) {α β : ℝ} (hs : 0≤α*β) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (m : HistoryTangent n j) :
    0≤deriv (deriv (normalizerRay n j (α*β) V m)) 0 := by
  apply Mettapedia.Analysis.second_derivative_nonneg_of_isLocalMin
    (hc:=(normalizerRay_regular n j (α*β) V m).continuousAt)
  change ∀ᶠ t : ℝ in 𝓝 (0:ℝ),normalizerRay n j (α*β) V m 0≤normalizerRay n j (α*β) V m t
  filter_upwards [] with t
  rw [normalizerRay_zero n j hs V hV m]
  exact normalizer_nonneg n hs j _

lemma contact_zero_decomposition {α : ℝ} (hα : 0≤α) (n j : ℕ) (β : ℝ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (A : CoarseTangent n) (m : HistoryTangent n j) :
    contact n j β α V A m 0=β*‖rowL n j α V (A,m)‖^2+
      deriv (deriv (normalizerRay n j (α*β) V m)) 0 := by
  have hd := deriv2_ray (contDiff_cost n j β α V A m) ((0:ℝ),(0:HistoryTangent n j)) ((1:ℝ),0) 0
  simp only [zero_smul,add_zero] at hd
  have he : (fun t : ℝ=>cost n j β α V A m (((0:ℝ),(0:HistoryTangent n j))+t • ((1:ℝ),0)))=
      (fun t=>β*classicalRay n j α V A m t+normalizerRay n j (α*β) V m t) := by
    funext t
    simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,smul_zero,zero_add] using
      cost_at_zero_noise n j β α V A m t
  rw [he,deriv_deriv_add_of_contDiffAt (contDiffAt_const.mul (classicalRay_regular n j α V A m))
    (normalizerRay_regular n j (α*β) V m),deriv2_const_mul] at hd
  have hj := (joint_hessian hα V hV (A,m)).deriv
  change deriv (deriv (classicalRay n j α V A m)) 0=‖rowL n j α V (A,m)‖^2 at hj
  rw [hj] at hd
  exact hd.symm

/-- At zero noise every finite-parameter normalizer contact is nonnegative; full history-shift mass is retained. -/
lemma remainderContact_zero_bounds {α β : ℝ} (hα : 0≤α) (hs : 0≤α*β) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (A : CoarseTangent n) (m : HistoryTangent n j) (hm : StationaryLift n j α V A m) :
    0≤remainderContact n j β α V A m 0 ∧
      remainderContact n j β α V A m 0≤4194304*SU2HaarLaplace.coordinateMass m := by
  have h := contact_zero_decomposition hα n j β V hV A m
  have hq := quadratic_normalForm n j β α V A m hm ((1:ℝ),(0:HistoryTangent n j))
  simp only [quadratic,one_smul,zero_add,map_zero,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),
    mul_zero,one_pow,mul_one] at hq
  have hc := contact_eq_remainder n j β α V A m hm (0:HistoryTangent n j)
  have he : remainderContact n j β α V A m 0=deriv (deriv (normalizerRay n j (α*β) V m)) 0 := by
    nlinarith only [h,hq,hc]
  rw [he]
  exact ⟨normalizerRay_second_nonneg n j hs V hV m,
    (le_abs_self _).trans (normalizerRay_second_bound n j hs V m)⟩


lemma freeEnergyRay_eq_generated (n j : ℕ) (β α : ℝ) (V : Field n)
    (A : CoarseTangent n) (t : ℝ) :
    freeEnergyRay n j β α V A t=generatedFreeEnergy n j β α (coarseRay n V A t)-
      Real.log (relativeDensity n j β α 1) := by
  rw [generatedFreeEnergy,Real.log_div (relativeDensity_pos n j β α _).ne'
    (relativeDensity_pos n j β α 1).ne']
  unfold freeEnergyRay
  ring

/-- The same identity for the existing normalized generated free energy, without a beta division. -/
lemma generated_curvature_schur_identity (n j : ℕ) (β α : ℝ) (V : Field n)
    (A : CoarseTangent n) (m : HistoryTangent n j) (hm : StationaryLift n j α V A m) :
    deriv (deriv (fun t=>generatedFreeEnergy n j β α (coarseRay n V A t))) 0=
      2*β*generatedQuadratic n j α V A+
        (∫b,remainderContact n j β α V A m b ∂law n j β α V)-
      _root_.ProbabilityTheory.covariance (remainderScore n j β α V A m)
        (remainderScore n j β α V A m) (law n j β α V) := by
  have he : freeEnergyRay n j β α V A=(fun t=>generatedFreeEnergy n j β α (coarseRay n V A t)-
      Real.log (relativeDensity n j β α 1)) := funext (freeEnergyRay_eq_generated n j β α V A)
  have h := curvature_schur_identity n j β α V A m hm
  rw [he,deriv_sub_const_fun] at h
  exact h

lemma score_zero {α β : ℝ} (hα : 0≤α) (hβ : 0≤β) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : CoarseTangent n) (m : HistoryTangent n j) :
    score n j β α V A m 0=0 := by
  have h0 : cost n j β α V A m (0,(0:HistoryTangent n j))=0 := by
    rw [cost_at_zero_noise,normalizerRay_zero n j (mul_nonneg hα hβ) V hV m]
    unfold classicalRay coarseRay
    rw [leftVariation_zero]
    simp only [fixedRay,zero_smul,fixedChart_zero,historyAction_one,hV,mul_zero,add_zero]
  have hm0 : IsLocalMin (fun t : ℝ=>cost n j β α V A m (t,0)) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 (0:ℝ),cost n j β α V A m (0,0)≤cost n j β α V A m (t,0)
    filter_upwards [] with t
    rw [h0]
    exact historyCost_nonneg n j hβ hα _
  have hd := deriv_ray ((contDiff_cost n j β α V A m).differentiable (by norm_num))
    ((0:ℝ),(0:HistoryTangent n j)) ((1:ℝ),0) 0
  simp only [zero_smul,add_zero] at hd
  have he : (fun t : ℝ=>cost n j β α V A m (((0:ℝ),(0:HistoryTangent n j))+t • ((1:ℝ),0)))=
      (fun t=>cost n j β α V A m (t,0)) := by funext t;congr 1;simp
  rw [he] at hd
  exact hd.symm.trans hm0.deriv_eq_zero

lemma remainderScore_zero {α β : ℝ} (hα : 0≤α) (hβ : 0≤β) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : CoarseTangent n) (m : HistoryTangent n j)
    (hm : StationaryLift n j α V A m) : remainderScore n j β α V A m 0=0 := by
  rw [←score_eq_remainder n j β α V A m hm]
  exact score_zero hα hβ n j V hV A m


/-- The posterior normalization is the actual generated relative density. -/
lemma integral_law (n j : ℕ) (β α : ℝ) (V : Field n) (f : HistoryTangent n j→ℝ) :
    (∫b,f b ∂law n j β α V)=
      (∫b,f b*Real.exp (-historyCost n j β α (V,fixedChart n j V b))
        ∂Measure.pi (fun _ : NoiseIndex n j=>logHaar))/relativeDensity n j β α V := by
  rw [law,Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg]
  have h := partition_eq n j β α V (0:CoarseTangent n) (0:HistoryTangent n j) 0
  have hd : (∫b,Real.exp (-historyCost n j β α (V,fixedChart n j V b))
      ∂Measure.pi (fun _ : NoiseIndex n j=>logHaar))=relativeDensity n j β α V := by
    simpa only [cost_zero,coarseRay,leftVariation_zero] using h
  rw [hd]


/-! ## Pointwise nonlinear contact control near a flat reference -/

def translatedHistory (n j : ℕ) (V : Field n) (m B : HistoryTangent n j) (t : ℝ) : History n j :=
  fixedRootMap n j V (shift n j m t*(fun i=>expChart (B i)))

lemma relative_translatedHistory (n j : ℕ) (V : Field n) (m B : HistoryTangent n j)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1) (hB : ∀i,‖B i‖≤r) :
    RelativeHistoryJet n j (translatedHistory n j V m B) (fixedRay n j V m)
      (fixedAmplitudes n j (fun i=>3*‖m i‖)) (3*r) := by
  apply relative_fixedRootMap n j V _ _ _ (by positivity)
  intro i
  have hm := relativeUnitCurveJet_logRay (B:=0) (by simp) (m i)
  have hb := relativeUnitCurveJet_logRay ((hB i).trans hrsmall) (0:Vector)
  have h := (hm.mul hb).mono_distance (by
    simpa only [norm_zero,mul_zero,zero_add] using
      mul_le_mul_of_nonneg_left (hB i) (by norm_num : (0:ℝ)≤3))
  simpa only [translatedHistory,shift,Pi.mul_apply,Pi.smul_apply,quaternion_mul,zero_add,zero_smul,smul_zero,add_zero,
    expChart_zero,quaternion_one,mul_one,norm_zero,mul_zero] using h

lemma relative_coarseRay (n : ℕ) (V : Field n) (A : CoarseTangent n)
    {d : ℝ} (hd : 0≤d) (l : Link 4 n) :
    RelativeUnitCurveJet (fun t=>quaternion (coarseRay n V A t l))
      (fun t=>quaternion (coarseRay n V A t l)) 0 (3*‖A l‖) d := by
  have h := (relativeUnitCurveJet_logRay (B:=0) (by simp) (A l)).mul
    (RelativeUnitCurveJet.const (V l) 0)
  simpa only [coarseRay,leftVariation,vectorL_imaginary,quaternion_mul,zero_add,norm_zero,mul_zero,add_zero] using
    h.mono_distance (by simpa only [norm_zero,mul_zero,add_zero] using hd)

lemma translated_action_second_error {α : ℝ} (hα : 0≤α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : CoarseTangent n)
    (m B : HistoryTangent n j) {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    |deriv (deriv (fun t=>historyAction n j α (coarseRay n V A t,translatedHistory n j V m B t))) 0-
      ‖rowL n j α V (A,m)‖^2|≤16777216*(1+α)*r*
        (SU2HaarLaplace.coordinateMass m+SU2HaarLaplace.coordinateMass A) := by
  have hh := relative_translatedHistory n j V m B hr (by linarith) hB
  have hk := aligned_coarse_change n j (fun _=>V) (coarseRay n V A) (fixedRay n j V m)
    (by rw [coarseRay,leftVariation_zero]) (aligned_fixedRay n j V m)
  have he := historyAction_hessian_variation hα (translatedHistory n j V m B) (fixedRay n j V m)
    (fixedAmplitudes n j (fun i=>3*‖m i‖)) (coarseRay n V A) (coarseRay n V A) (fun l=>3*‖A l‖)
    (by positivity) (by linarith : 3*r≤1/22) hh (relative_coarseRay n V A (by positivity)) hk
  have hj := (joint_hessian hα V hV (A,m)).deriv
  change deriv (deriv (fun t=>historyAction n j α (coarseRay n V A t,fixedRay n j V m t))) 0=_ at hj
  rw [hj,fixedAmplitudes_three_mass] at he
  have ha : MaxwellAveragedGap.mass (fun l : Link 4 n=>3*‖A l‖)=9*SU2HaarLaplace.coordinateMass A := by
    rw [MaxwellAveragedGap.mass,SU2HaarLaplace.coordinateMass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [ha] at he
  have hm0 : 0≤SU2HaarLaplace.coordinateMass m := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have ha0 : 0≤SU2HaarLaplace.coordinateMass A := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hpos := mul_nonneg (add_nonneg zero_le_one hα) (mul_nonneg hr (add_nonneg hm0 ha0))
  exact he.trans (by nlinarith only [hpos])

/-- A pointwise contact comparison; its history and boundary mass budgets are not replaced by curvature energy. -/
lemma contact_near_zero_error {α β : ℝ} (hα : 0≤α) (hβ : 0≤β) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : CoarseTangent n)
    (m B : HistoryTangent n j) {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    |contact n j β α V A m B-β*‖rowL n j α V (A,m)‖^2|≤
      16777216*(1+α)*β*r*(SU2HaarLaplace.coordinateMass m+SU2HaarLaplace.coordinateMass A)+
        4194304*SU2HaarLaplace.coordinateMass m := by
  have hh := relative_translatedHistory n j V m B hr (by linarith) hB
  have hk := aligned_coarse_change n j (fun _=>V) (coarseRay n V A) (fixedRay n j V m)
    (by rw [coarseRay,leftVariation_zero]) (aligned_fixedRay n j V m)
  have hc := hh.wellCentered (by positivity) (by linarith : 3*r≤1/22) (coarseRay n V A) hk
  have hclass := (historyAction_pair_regular (α:=α) (translatedHistory n j V m B) (fixedRay n j V m)
    (fixedAmplitudes n j (fun i=>3*‖m i‖)) (coarseRay n V A) (coarseRay n V A) (fun l=>3*‖A l‖)
    (by positivity) (by linarith : 3*r≤1/22) hh (relative_coarseRay n V A (by positivity)) hk).1
  have hcost : ContDiffAt ℝ 2 (fun t=>cost n j β α V A m (t,B)) 0 :=
    ((contDiff_cost n j β α V A m).comp (by fun_prop)).contDiffAt
  have hnorm := historyCost_second_error n (mul_nonneg hα hβ) j (coarseRay n V A)
    (translatedHistory n j V m B) hh.smooth_left hc
  have hmass := hh.jetMass_le
  rw [fixedAmplitudes_three_mass] at hmass
  have hm0 : 0≤SU2HaarLaplace.coordinateMass m := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hn : |deriv (deriv (fun t=>cost n j β α V A m (t,B)-
      β*historyAction n j α (coarseRay n V A t,translatedHistory n j V m B t))) 0|≤
        4194304*SU2HaarLaplace.coordinateMass m := hnorm.trans (by linarith only [hmass,hm0])
  have hlin := Mettapedia.Analysis.deriv_deriv_linearCombination hcost hclass 1 (-β)
  simp only [one_mul,neg_mul] at hlin
  have hd := deriv2_ray (contDiff_cost n j β α V A m) ((0:ℝ),B) ((1:ℝ),0) 0
  simp only [zero_smul,add_zero] at hd
  have he : (fun t : ℝ=>cost n j β α V A m (((0:ℝ),B)+t • ((1:ℝ),0)))=
      (fun t=>cost n j β α V A m (t,B)) := by funext t;congr 1;simp
  rw [he] at hd
  change deriv (deriv (fun t=>cost n j β α V A m (t,B))) 0=contact n j β α V A m B at hd
  rw [show (fun t=>cost n j β α V A m (t,B)+-(β*historyAction n j α
      (coarseRay n V A t,translatedHistory n j V m B t)))=
      (fun t=>cost n j β α V A m (t,B)-β*historyAction n j α
      (coarseRay n V A t,translatedHistory n j V m B t)) by rfl] at hlin
  rw [hlin,hd] at hn
  have ha := translated_action_second_error hα n j V hV A m B hr hrsmall hB
  calc
    _ = |(contact n j β α V A m B-β*deriv (deriv (fun t=>historyAction n j α
        (coarseRay n V A t,translatedHistory n j V m B t))) 0)+
        β*(deriv (deriv (fun t=>historyAction n j α
        (coarseRay n V A t,translatedHistory n j V m B t))) 0-‖rowL n j α V (A,m)‖^2)| := by congr 1;ring
    _ ≤ |contact n j β α V A m B-β*deriv (deriv (fun t=>historyAction n j α
        (coarseRay n V A t,translatedHistory n j V m B t))) 0|+
        |β*(deriv (deriv (fun t=>historyAction n j α
        (coarseRay n V A t,translatedHistory n j V m B t))) 0-‖rowL n j α V (A,m)‖^2)| := abs_add_le _ _
    _ = |contact n j β α V A m B-β*deriv (deriv (fun t=>historyAction n j α
        (coarseRay n V A t,translatedHistory n j V m B t))) 0|+
        β*|deriv (deriv (fun t=>historyAction n j α
        (coarseRay n V A t,translatedHistory n j V m B t))) 0-‖rowL n j α V (A,m)‖^2| := by
      rw [abs_mul,abs_of_nonneg hβ]
    _ ≤ 4194304*SU2HaarLaplace.coordinateMass m+β*(16777216*(1+α)*r*
        (SU2HaarLaplace.coordinateMass m+SU2HaarLaplace.coordinateMass A)) :=
      add_le_add hn (mul_le_mul_of_nonneg_left ha hβ)
    _ = _ := by ring


/-- Explicit pointwise bound on the compensated nonlinear contact, with volume-independent coefficients. -/
lemma remainderContact_near_zero_bound {α β : ℝ} (hα : 0≤α) (hβ : 0≤β) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : CoarseTangent n)
    (m : HistoryTangent n j) (hm : StationaryLift n j α V A m) (B : HistoryTangent n j)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    |remainderContact n j β α V A m B|≤
      16777216*(1+α)*β*r*(SU2HaarLaplace.coordinateMass m+SU2HaarLaplace.coordinateMass A)+
        4194304*SU2HaarLaplace.coordinateMass m := by
  have h := contact_near_zero_error hα hβ n j V hV A m B hr hrsmall hB
  have hq : β*‖rowL n j α V (A,m)‖^2=2*β*generatedQuadratic n j α V A := by
    rw [stationary_row_norm n j α V A m hm]
    ring
  rw [hq,contact_eq_remainder n j β α V A m hm,add_sub_cancel_left] at h
  exact h



/-- The signed error bound applies to the existing normalized generated free energy. -/
lemma generated_curvature_schur_lower {α β : ℝ} (hα : 4≤α) (hβ : 0≤β) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (A : CoarseTangent n) (m : HistoryTangent n j) (hm : StationaryLift n j α V A m) :
    (β/9)*fieldEnergy V (fun e=>imaginary (A e))-
      (∫b,|remainderContact n j β α V A m b| ∂law n j β α V)-
      (∫b,(remainderScore n j β α V A m b)^2 ∂law n j β α V)≤
        deriv (deriv (fun t=>generatedFreeEnergy n j β α (coarseRay n V A t))) 0 := by
  have he : freeEnergyRay n j β α V A=(fun t=>generatedFreeEnergy n j β α (coarseRay n V A t)-
      Real.log (relativeDensity n j β α 1)) := funext (freeEnergyRay_eq_generated n j β α V A)
  have h := curvature_schur_lower hα hβ n j V hV A m hm
  rw [he,deriv_sub_const_fun] at h
  exact h

end Mettapedia.QuantumTheory.YangMills.WilsonHaarSchurResponse
