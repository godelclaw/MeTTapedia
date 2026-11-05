/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurvedReserve
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalSourceVariance

/-!
# Fresh physical sources under the regular generated Wilson prior

Let lambda be `WilsonCurvedReserve.conditionalRate`, chosen before volume
and retained background. The actual next conditional Hamiltonian contains
the completed first regular prior, the next normalized kernel and the
logarithmic Haar Jacobian. On the curved thermal window its Hessian is at
least lambda*beta/2 times independent root-coordinate mass.

For the physical source F_T equal to a selected sum of Wilson plaquette
energies of the next input field, define H_t=H-t*beta*F_T. The fresh interval
0<=t<=lambda/38592 pays its Hessian debit 9648*t*beta and leaves
D2 H_t>=lambda*beta/4. The existing physical gradient bound
|D F_P[A]|^2<=48*F_P*mass(A) then gives

  Var_t(F_P) <= 192/(beta*lambda) * E_t(F_P).

T and P may differ. The normalized domain is the product of radius-r
three-dimensional balls, with 0<2*r<=p/sqrt(beta). Its enclosing box is
paid by the same thermal window. All inherited Chart hypotheses, R.p<=p,
R.n=doubleIndex n, the reference-lift alignment, beta>=thermalThreshold(p),
retained curvature<=p/sqrt(beta), 4<=delta<=8, and the stated bounds on
cutoff, twice the first radius and first exterior remain explicit.

The identical variance constant holds after freezing arbitrary root
coordinates, with the current exterior bounded by 2*r. Boundary-crossing
plaquettes are retained. This does not allow an uncontrolled bad exterior.

`sourceLaw_probability` and `source_integral_density` retain normalization
and identify the law with the sourced prior-times-kernel chart density.
`WilsonRegularHistory` identifies this prior with the primitive Wilson
regular fiber when the first radius and exterior obey its half-cutoff
conditions. No earlier source rate is transported or compounded.

These are regular conditional estimates for this specific generated prior.
They do not bound the uncentered source mean, the shift of its minimum,
locally modified full-Haar partition ratios, connected bad interfaces,
arbitrary generated priors, or additive running of the coupling.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512
open Finset MeasureTheory Set Filter
open scoped Classical Quaternion InnerProductSpace Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentSources
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonAveragedRooted
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedNormalizer
open WilsonRegularCovariance WilsonRegularOutput WilsonRegularCurrent WilsonCurrentChart
open WilsonCurvedReserve (conditionalRate conditionalRate_pos thermalThreshold)
open WilsonConditionalSources (selectedEnergy contDiff_selectedEnergy selectedEnergy_hessian_bound)
open WilsonConditionalSourceVariance (selectedEnergy_gradient_basis_square)
open Mettapedia.ProbabilityTheory.LogConcave

lemma hamiltonian_smooth_at (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (s : ℝ) (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (B : Tangent n) (hB : ‖B‖<1) : ContDiffAt ℝ 2 (hamiltonian R hn s V) B := by
  apply (prior_chart_smooth R hn V hbase).contDiffAt.add
  apply ContDiffAt.add
  · apply ContDiffAt.sum
    intro l _
    exact (((WilsonConditionalThird.analytic_relativeKernelCost s (V l)).comp
      (contDiff_mean_rootedChart n V l)).of_le (by simp)).contDiffAt
  · apply ContDiffAt.sum
    intro i _
    have hbi : ‖B i‖<Real.pi := (norm_le_pi_norm B i).trans_lt
      (hB.trans (by linarith [Real.two_le_pi]))
    exact (((contDiffAt_haarPotential hbi).of_le (by simp : (2:ℕ∞ω)≤ω)).comp B
      (f:=fun X : Tangent n=>X i) (by fun_prop))


lemma thermal_window_le {p : ℝ} (hp : 0≤p) (R : Chart)
    (hβ : thermalThreshold p≤R.β) : p/Real.sqrt R.β≤1/66 := by
  have h:=thermal_chart_budget (δ:=4) hp (by positivity [conditionalRate_pos])
    (show 0<R.β by linarith [R.coupling]) (by norm_num)
    ((le_max_left _ _).trans hβ)
  exact h.1

lemma hamiltonian_curvature_lower {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {δ : ℝ} (hδ4 : 4≤δ) (hδ8 : δ≤8)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (B A : Tangent n) (hB : ∀i,‖B i‖≤p/Real.sqrt R.β) :
    (conditionalRate/2*R.β)*SU2HaarLaplace.coordinateMass A≤
      fderiv ℝ (fderiv ℝ (hamiltonian R hn (δ*R.β) V)) B A A := by
  have hw:=thermal_window_le hp R hβ
  have hnB : ‖B‖<1 := (pi_norm_le_iff_of_nonneg (show 0≤p/Real.sqrt R.β by positivity)).mpr hB |>.trans_lt
    (hw.trans_lt (by norm_num))
  have hDom : B∈logDomain (RootIndex n) := by
    intro i _
    rw [Metric.mem_ball,dist_zero_right]
    exact (hB i).trans_lt (hw.trans_lt (by linarith [Real.two_le_pi]))
  have h:=WilsonCurvedReserve.normalized_curved_chart_reserve hp R hn hδ4 hδ8 V hbase
    hparam hreg hβ hcutoff hradius hb B A hB
  rw [normalized_chart_second R hn _ V B A hDom,
    deriv2_ray_at (hamiltonian_smooth_at R hn _ V hbase B hnB) A] at h
  exact h

/-- A fresh source interval, independent of volume and prior source rates. -/
def sourceRate : ℝ := conditionalRate/38592
lemma sourceRate_pos : 0<sourceRate := div_pos conditionalRate_pos (by norm_num)
lemma sourceRate_budget : sourceRate*9648=conditionalRate/4 := by unfold sourceRate;ring

def sourceHamiltonian (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (X : Tangent n) : ℝ :=
  hamiltonian R hn s V X-t*R.β*selectedEnergy n V T X

def sourceLaw (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (t r : ℝ) : Measure (Tangent n) :=
  (volume.restrict (Metric.closedBall 0 r)).tilted (fun X=>-sourceHamiltonian R hn s V T t X)

lemma sourceHamiltonian_smooth_at (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (s : ℝ) (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B : Tangent n) (hB : ‖B‖<1) :
    ContDiffAt ℝ 2 (sourceHamiltonian R hn s V T t) B :=
  (hamiltonian_smooth_at R hn s V hbase B hB).sub
    (contDiffAt_const.mul ((contDiff_selectedEnergy n V T).of_le (by simp)).contDiffAt)

lemma source_curvature_lower {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {δ : ℝ} (hδ4 : 4≤δ) (hδ8 : δ≤8)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (T : Finset (Plaquette 4 (doubleIndex n))) {t : ℝ} (ht0 : 0≤t) (ht : t≤sourceRate)
    (B A : Tangent n) (hB : ∀i,‖B i‖≤p/Real.sqrt R.β) :
    (conditionalRate/4*R.β)*SU2HaarLaplace.coordinateMass A≤
      fderiv ℝ (fderiv ℝ (sourceHamiltonian R hn (δ*R.β) V T t)) B A A := by
  have hw:=thermal_window_le hp R hβ
  have hnB : ‖B‖<1 := (pi_norm_le_iff_of_nonneg (show 0≤p/Real.sqrt R.β by positivity)).mpr hB |>.trans_lt
    (hw.trans_lt (by norm_num))
  have hH:=hamiltonian_smooth_at R hn (δ*R.β) V hbase B hnB
  have hF : ContDiffAt ℝ 2 (selectedEnergy n V T) B :=
    ((contDiff_selectedEnergy n V T).of_le (by simp)).contDiffAt
  have heq : sourceHamiltonian R hn (δ*R.β) V T t=
      hamiltonian R hn (δ*R.β) V-(fun X : Tangent n=>(t*R.β) • selectedEnergy n V T X) := rfl
  have he : fderiv ℝ (fderiv ℝ (sourceHamiltonian R hn (δ*R.β) V T t)) B A A=
      fderiv ℝ (fderiv ℝ (hamiltonian R hn (δ*R.β) V)) B A A-
        t*R.β*fderiv ℝ (fderiv ℝ (selectedEnergy n V T)) B A A := by
    rw [heq]
    have hh := iteratedFDeriv_sub_apply hH (hF.const_smul (t*R.β))
    rw [iteratedFDeriv_const_smul_apply' (a:=t*R.β) hF] at hh
    have hc := congrArg (fun L : (Tangent n) [×2]→L[ℝ] ℝ=>L ![A,A]) hh
    simpa only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,iteratedFDeriv_two_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one] using hc
  rw [he]
  have h0:=hamiltonian_curvature_lower hp R hn hδ4 hδ8 V hbase hparam hreg hβ hcutoff hradius hb B A hB
  have hf:=(abs_le.mp (selectedEnergy_hessian_bound n V T B A
    (fun i=>(hB i).trans (hw.trans (by norm_num))))).2
  have hload : t*9648≤conditionalRate/4 := by
    calc
      _≤sourceRate*9648:=mul_le_mul_of_nonneg_right ht (by norm_num)
      _=conditionalRate/4:=sourceRate_budget
  have hβ0 : 0≤R.β:=by linarith [R.coupling]
  have hM : 0≤SU2HaarLaplace.coordinateMass A:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hs:=mul_le_mul_of_nonneg_left hf (mul_nonneg ht0 hβ0)
  have hl:=mul_le_mul_of_nonneg_right hload (mul_nonneg hβ0 hM)
  change _≤9648*SU2HaarLaplace.coordinateMass A at hf
  change t*R.β* _≤t*R.β*(9648*SU2HaarLaplace.coordinateMass A) at hs
  nlinarith only [h0,hs,hl]

/-- The tilted physical-source variance is re-derived from the actual
current regular Hamiltonian. T and P may be different selected sets. -/
theorem selectedEnergy_variance_le {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {δ : ℝ} (hδ4 : 4≤δ) (hδ8 : δ≤8)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (T P : Finset (Plaquette 4 (doubleIndex n))) {t r : ℝ}
    (ht0 : 0≤t) (ht : t≤sourceRate) (hr : 0<r) (hrwindow : 2*r≤p/Real.sqrt R.β) :
    _root_.ProbabilityTheory.variance (selectedEnergy n V P) (sourceLaw R hn (δ*R.β) V T t r)≤
      (192/(R.β*conditionalRate))*(∫X,selectedEnergy n V P X ∂sourceLaw R hn (δ*R.β) V T t r) := by
  have hw:=thermal_window_le hp R hβ
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have hF : ContDiff ℝ 2 (selectedEnergy n V P) := (contDiff_selectedEnergy n V P).of_le (by simp)
  have hh:=euclideanBlock_variance_le hr (hrwindow.trans_lt (hw.trans_lt (by norm_num : (1/66:ℝ)<1)))
    (sourceHamiltonian R hn (δ*R.β) V T t) (selectedEnergy n V P) (fun X=>48*selectedEnergy n V P X)
    (fun X hX=>sourceHamiltonian_smooth_at R hn _ V hbase T t X hX) hF (contDiff_const.mul hF)
    (show 0<conditionalRate/4*R.β by positivity [conditionalRate_pos])
    (fun X hX A=>source_curvature_lower hp R hn hδ4 hδ8 V hbase hparam hreg hβ hcutoff hradius hb T ht0 ht X A
      (fun i=>(norm_le_pi_norm X i).trans (hX.trans hrwindow)))
    (fun X _=>selectedEnergy_gradient_basis_square n V P X)
  rw [←volume_restrict_closedBall_eq_ball (0 : Tangent n) hr.ne',integral_const_mul] at hh
  change _≤(48*(∫X,selectedEnergy n V P X ∂sourceLaw R hn (δ*R.β) V T t r))/(conditionalRate/4*R.β) at hh
  convert! hh using 1
  field_simp [hβ0.ne',conditionalRate_pos.ne']
  ring

lemma sourceLaw_probability (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (s : ℝ) (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    IsProbabilityMeasure (sourceLaw R hn s V T t r) := by
  unfold sourceLaw
  rw [volume_restrict_closedBall_eq_ball _ hr.ne']
  apply ball_tilted_probability _ hr
  intro X hX
  have hx : ‖X‖<1 := (show ‖X‖≤r by simpa only [Metric.mem_closedBall,dist_zero_right] using hX).trans_lt hr1
  exact (sourceHamiltonian_smooth_at R hn s V hbase T t X hx).continuousAt.continuousWithinAt

lemma sourcePartition_pos (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (s : ℝ) (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    0<∫X in Metric.closedBall (0 : Tangent n) r,Real.exp (-sourceHamiltonian R hn s V T t X) := by
  have : IsProbabilityMeasure ((volume.restrict (Metric.closedBall (0 : Tangent n) r)).tilted
      (fun X=>-sourceHamiltonian R hn s V T t X)) :=
    sourceLaw_probability R hn s V hbase T t hr hr1
  exact integral_exp_pos_of_tilted_probability _ (fun X=>-sourceHamiltonian R hn s V T t X)

lemma exp_neg_sourceHamiltonian (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (s : ℝ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ)
    {X : Tangent n} (hX : X∈logDomain (RootIndex n)) :
    Real.exp (-sourceHamiltonian R hn s V T t X)=
      (Real.exp (t*R.β*selectedEnergy n V T X)*chartDensity R hn s V X)*
        Real.exp (-(Fintype.card (Link 4 n):ℝ)*Real.log (SU2WilsonAveragedKernel.rho s (1:ℍ) 1)) := by
  rw [sourceHamiltonian,neg_sub,sub_eq_add_neg,Real.exp_add,exp_neg_hamiltonian R hn s V hX]
  ring

/-- Source insertion in the genuine prior-times-kernel density. The Haar
Jacobian and both normalizations are retained; the vacuum constant cancels. -/
theorem source_integral_density (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (s : ℝ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ)
    {r : ℝ} (hr1 : r<1) (F : Tangent n→ℝ) :
    (∫X,F X ∂sourceLaw R hn s V T t r)=
      (∫X in Metric.closedBall (0 : Tangent n) r,
        F X*(Real.exp (t*R.β*selectedEnergy n V T X)*chartDensity R hn s V X))/
      (∫X in Metric.closedBall (0 : Tangent n) r,
        Real.exp (t*R.β*selectedEnergy n V T X)*chartDensity R hn s V X) := by
  let c:=Real.exp (-(Fintype.card (Link 4 n):ℝ)*Real.log (SU2WilsonAveragedKernel.rho s (1:ℍ) 1))
  let w (X : Tangent n):=Real.exp (t*R.β*selectedEnergy n V T X)*chartDensity R hn s V X
  have he (X : Tangent n) (hX : X∈Metric.closedBall 0 r) :
      Real.exp (-sourceHamiltonian R hn s V T t X)=w X*c := by
    apply exp_neg_sourceHamiltonian
    intro i _
    rw [Metric.mem_ball,dist_zero_right]
    exact (norm_le_pi_norm X i).trans_lt
      ((show ‖X‖≤r by simpa only [Metric.mem_closedBall,dist_zero_right] using hX).trans_lt
        (hr1.trans (by linarith [Real.two_le_pi])))
  unfold sourceLaw
  rw [integral_tilted_neg]
  have hnum : (∫X in Metric.closedBall (0 : Tangent n) r,F X*Real.exp (-sourceHamiltonian R hn s V T t X))=
      (∫X in Metric.closedBall (0 : Tangent n) r,F X*w X)*c := by
    rw [←integral_mul_const]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro X hX
    dsimp only
    rw [he X hX]
    ring
  have hden : (∫X in Metric.closedBall (0 : Tangent n) r,Real.exp (-sourceHamiltonian R hn s V T t X))=
      (∫X in Metric.closedBall (0 : Tangent n) r,w X)*c := by
    rw [←integral_mul_const]
    exact setIntegral_congr_fun measurableSet_closedBall he
  rw [hnum,hden,mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- Freezing preserves the physical source's self-bounding gradient,
including plaquettes crossing the boundary of the selected coordinates. -/
lemma frozen_source_gradient_square (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n)) (b : Tangent n)
    (X A : S→Vector) :
    (fderiv ℝ (fun Y=>selectedEnergy n V T (freezeCoordinates S b Y)) X A)^2≤
      48*selectedEnergy n V T (freezeCoordinates S b X)*(∑i,‖A i‖^2) := by
  have hd : HasFDerivAt (freezeCoordinates S b) (insertCoordinates S) X := by
    change HasFDerivAt (fun Y : S→Vector=>insertCoordinates S Y+(fun i=>if i∈S then 0 else b i))
      (insertCoordinates S) X
    exact (insertCoordinates (V:=Vector) S).hasFDerivAt.add_const _
  have hF:=((contDiff_selectedEnergy n V T).differentiable (by simp) (freezeCoordinates S b X)).hasFDerivAt.comp X hd
  dsimp only [Function.comp_def] at hF
  rw [hF.fderiv,ContinuousLinearMap.comp_apply]
  have h:=WilsonConditionalSourceVariance.selectedEnergy_gradient_square n V T
    (freezeCoordinates S b X) (insertCoordinates S A)
  simpa only [Mettapedia.ProbabilityTheory.LocalConvexity.mass,sum_norm_sq_insertCoordinates] using h

/-- The same fresh variance constant holds in every conditional region,
with its actual regular exterior and boundary plaquettes left explicit. -/
theorem fiber_selectedEnergy_variance_le {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {δ : ℝ} (hδ4 : 4≤δ) (hδ8 : δ≤8)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (T P : Finset (Plaquette 4 (doubleIndex n))) {t r : ℝ}
    (ht0 : 0≤t) (ht : t≤sourceRate) (hr : 0<r) (hrwindow : 2*r≤p/Real.sqrt R.β)
    (S : Finset (RootIndex n)) (b : Tangent n) (hb' : ∀i∉S,‖b i‖≤2*r) :
    let μ := (volume.restrict (Metric.closedBall (0 : S→Vector) r)).tilted
      (fun X=>-sourceHamiltonian R hn (δ*R.β) V T t (freezeCoordinates S b X))
    _root_.ProbabilityTheory.variance (fun X=>selectedEnergy n V P (freezeCoordinates S b X)) μ≤
      (192/(R.β*conditionalRate))*(∫X,selectedEnergy n V P (freezeCoordinates S b X) ∂μ) := by
  dsimp only
  have hw:=thermal_window_le hp R hβ
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  let F : (S→Vector)→ℝ:=fun X=>selectedEnergy n V P (freezeCoordinates S b X)
  have hF : ContDiff ℝ 2 F := ((contDiff_selectedEnergy n V P).of_le (by simp)).comp
    (contDiff_freezeCoordinates S b)
  have hh:=euclideanBlock_fiber_variance_le_of_exterior_le hr
    (hrwindow.trans_lt (hw.trans_lt (by norm_num : (1/66:ℝ)<1)))
    (sourceHamiltonian R hn (δ*R.β) V T t)
    (fun X hX=>sourceHamiltonian_smooth_at R hn _ V hbase T t X hX)
    (show 0<conditionalRate/4*R.β by positivity [conditionalRate_pos])
    (fun X hX A=>source_curvature_lower hp R hn hδ4 hδ8 V hbase hparam hreg hβ hcutoff hradius hb T ht0 ht X A
      (fun i=>(norm_le_pi_norm X i).trans (hX.trans hrwindow))) S b hb' F (fun X=>48*F X)
    hF (contDiff_const.mul hF) (by
      intro X _
      exact sum_blockBasis_sq_le_of_apply_sq_le _
        (mul_nonneg (by norm_num) (WilsonConditionalSourceVariance.selectedEnergy_nonneg _ _ _ _))
        (fun A=>frozen_source_gradient_square n V P S b X A))
  rw [←volume_restrict_closedBall_eq_ball (0 : S→Vector) hr.ne',integral_const_mul] at hh
  convert! hh using 1
  field_simp [hβ0.ne',conditionalRate_pos.ne']
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentSources
