/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentMinimumSources

/-!
# Fixed chart margins for actual generated Wilson conditionals

The specified first regular Wilson integral is the prior of the actual
next conditional. Both normalized kernels and all Haar terms remain in
its Hamiltonian. A fixed positive enclosing radius is certified without
changing that prior, its first integration region, cutoff or exterior.
The auxiliary parameter 2*r0*sqrt(beta) is used only in curvature bounds.

Let C=max(1,T_old(1)+T_new(1)) for the existing thermal thresholds and
r0=min(centerGap/4608,1/(4*sqrt(C))). Both thresholds satisfy
T(p)<=T(1)*(1+p^2). The auxiliary parameter is therefore admissible once
beta>=2*C. For rho the minimum of the current moment localization rate,
the primitive center rate and factorDecayRate/256, set
W=49*exponentialVolumeBound(4,2*rho), lambda=the complementary rate,
F=48+sourceRate*referenceForceBudget and C_s=16*F*sqrt(W)/lambda.
All constants precede coupling, volume, retained field and source data.

Put C_c=max(1,max(current spatial centerConstant,C_s)),
theta0=r0/(4*C_c), and B(p)=max(2*C,(p/theta0)^2).
For beta>=B(p), the actual constrained minima on the radius-r0 product
ball have norm at most C_c*p/sqrt(beta)<=r0/4 and are stationary.
This holds for every reference source and every t in [0,sourceRate].
The sourced center depends on t and the selected source; the unsourced
center is chosen before all sources. The reference index does not count
actual nonlinear integrations.

Spatially weighted sourced coercivity is beta*lambda/16. The normalized
source-tilted law satisfies E|B_o-b_o|^2<=48*W/(beta*lambda).
The previous fixed-rate source moment bound also holds on this fixed
chart, with its actual source value at the unsourced minimum retained.
Neither that value, the entropy after the exact minimum shift nor the
full-Haar bad-region interfaces are paid here. Preservation through
arbitrary generated histories remains a separate obligation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
open Finset Set MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentChartMargin
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonAveragedBlock
open SU2WilsonAveragedRooted SU2WilsonAveragedSmallFieldHessian WilsonDyadicGeometry
open WilsonRegularCovariance WilsonRegularCurrent WilsonCurrentChart WilsonFixedChartSchur
open WilsonConditionalCenter (centerGap centerGap_pos)
open SU2WilsonAveragedConditionalLocality (rootOrigin)
open WilsonCurrentSpatial (rowBudget rowBudget_pos entryBudget entryBudget_pos hessian_decay majorant_weighted_row)
open WilsonConditionalReference (referenceEnergy referenceWeight referenceForceBudget referenceHessianBudget referenceWeightedHessianBudget)
open Mettapedia.ProbabilityTheory LogConcave LocalConvexity

private lemma max_majorant {a b A B u : ℝ} (hu : 0≤u)
    (ha : a≤A*u) (hb : b≤B*u) : max a b≤max A B*u :=
  max_le (ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu))
    (hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu))

private lemma square_majorant (a p : ℝ) : (a*p)^2≤a^2*(1+p^2) := by
  nlinarith only [sq_nonneg a]

lemma fixed_threshold_quadratic (p ε : ℝ) :
    fixedChartThreshold p ε≤fixedChartThreshold 1 ε*(1+p^2) := by
  unfold fixedChartThreshold
  apply max_majorant (by positivity)
  · nlinarith only [sq_nonneg p]
  · convert square_majorant (1/thermalTolerance ε) p using 1 ; ring

lemma chart_threshold_quadratic (p : ℝ) {ε : ℝ} (hε : 0<ε) :
    chartThreshold p ε≤chartThreshold 1 ε*(1+p^2) := by
  unfold chartThreshold
  apply max_majorant (by positivity) (fixed_threshold_quadratic p (ε/2))
  apply max_majorant (by positivity)
  · convert square_majorant 66 p using 1 ; ring
  apply max_majorant (by positivity)
  · convert square_majorant (4*14155776/ε) p using 1 <;> ring
  · have hc:=chartConstant_pos
    apply (div_le_iff₀ hε).mpr
    have he : 4*(224*1^2+chartConstant)/ε*(1+p^2)*ε=
        4*(224+chartConstant)*(1+p^2) := by field_simp
    rw [he]
    nlinarith only [mul_nonneg hc.le (sq_nonneg p)]

lemma curved_threshold_quadratic (p : ℝ) :
    WilsonCurvedReserve.thermalThreshold p≤WilsonCurvedReserve.thermalThreshold 1*(1+p^2) := by
  unfold WilsonCurvedReserve.thermalThreshold
  apply max_majorant (by positivity)
    (chart_threshold_quadratic p (by positivity [WilsonCurvedReserve.conditionalRate_pos]))
  apply max_majorant (by positivity)
  · convert square_majorant (1/WilsonCurvedReserve.curvatureWindow) p using 1 ; ring
  · convert square_majorant (4*WilsonCurvedReserve.chartDebit/WilsonCurvedReserve.conditionalRate) p using 1 <;> ring

lemma complementary_threshold_quadratic (p : ℝ) :
    WilsonComplementaryReserve.thermalThreshold p≤WilsonComplementaryReserve.thermalThreshold 1*(1+p^2) := by
  unfold WilsonComplementaryReserve.thermalThreshold
  apply max_majorant (by positivity)
    (chart_threshold_quadratic p (by positivity [WilsonComplementaryReserve.conditionalRate_pos]))
  apply max_majorant (by positivity)
  · convert square_majorant (1/WilsonComplementaryReserve.curvatureWindow) p using 1 ; ring
  · convert square_majorant (4*WilsonCurvedReserve.chartDebit/WilsonComplementaryReserve.conditionalRate) p using 1 <;> ring

def thresholdCoefficient : ℝ := max 1
  (WilsonCurvedReserve.thermalThreshold 1+WilsonComplementaryReserve.thermalThreshold 1)
lemma thresholdCoefficient_pos : 0<thresholdCoefficient :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)
lemma curved_threshold_le (p : ℝ) :
    WilsonCurvedReserve.thermalThreshold p≤thresholdCoefficient*(1+p^2) := by
  apply (curved_threshold_quadratic p).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (le_add_of_nonneg_right (WilsonComplementaryReserve.thermalThreshold_pos 1).le).trans (le_max_right _ _)
lemma complementary_threshold_le (p : ℝ) :
    WilsonComplementaryReserve.thermalThreshold p≤thresholdCoefficient*(1+p^2) := by
  apply (complementary_threshold_quadratic p).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (le_add_of_nonneg_left (WilsonCurvedReserve.thermalThreshold_pos 1).le).trans (le_max_right _ _)

def enclosingRadius : ℝ := min (centerGap/4608) (1/(4*Real.sqrt thresholdCoefficient))
lemma enclosingRadius_pos : 0<enclosingRadius := by
  unfold enclosingRadius
  positivity [centerGap_pos,thresholdCoefficient_pos]
lemma enclosingRadius_small : enclosingRadius≤centerGap/2304 :=
  (min_le_left _ _).trans (by have h:=centerGap_pos;linarith)
lemma enclosingRadius_budget : 4*thresholdCoefficient*enclosingRadius^2≤1/4 := by
  have hs:=Real.sqrt_pos.mpr thresholdCoefficient_pos
  have hr:=min_le_right (centerGap/4608) (1/(4*Real.sqrt thresholdCoefficient))
  change enclosingRadius≤_ at hr
  have h:=(le_div_iff₀ (by positivity : 0<4*Real.sqrt thresholdCoefficient)).mp hr
  have hh:=sq_le_sq₀ (show 0≤enclosingRadius*(4*Real.sqrt thresholdCoefficient) by positivity [enclosingRadius_pos]) (by norm_num : (0:ℝ)≤1)
  have hsq:=hh.mpr h
  have he : (enclosingRadius*(4*Real.sqrt thresholdCoefficient))^2=16*thresholdCoefficient*enclosingRadius^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt thresholdCoefficient_pos.le]
    ring
  rw [he] at hsq
  nlinarith only [hsq]

def auxiliaryParameter (β : ℝ) : ℝ := 2*enclosingRadius*Real.sqrt β
lemma auxiliaryParameter_nonneg (β : ℝ) : 0≤auxiliaryParameter β := by
  unfold auxiliaryParameter;positivity [enclosingRadius_pos]
lemma auxiliary_scale {β : ℝ} (hβ : 0<β) :
    auxiliaryParameter β/Real.sqrt β=2*enclosingRadius := by
  unfold auxiliaryParameter
  exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hβ).ne'
lemma auxiliary_threshold {β : ℝ} (hβ : 2*thresholdCoefficient≤β) :
    WilsonCurvedReserve.thermalThreshold (auxiliaryParameter β)≤β ∧
    WilsonComplementaryReserve.thermalThreshold (auxiliaryParameter β)≤β := by
  have hβ0 : 0<β:=lt_of_lt_of_le (by positivity [thresholdCoefficient_pos]) hβ
  have hb:=mul_le_mul_of_nonneg_right enclosingRadius_budget hβ0.le
  have he : thresholdCoefficient*(1+(auxiliaryParameter β)^2)=
      thresholdCoefficient+(4*thresholdCoefficient*enclosingRadius^2)*β := by
    unfold auxiliaryParameter
    rw [mul_pow,mul_pow,Real.sq_sqrt hβ0.le]
    ring
  have hh : thresholdCoefficient*(1+(auxiliaryParameter β)^2)≤β := by rw [he];nlinarith only [hb,hβ,hβ0.le]
  exact ⟨(curved_threshold_le _).trans hh,(complementary_threshold_le _).trans hh⟩


def sourceSpatialRate : ℝ := min WilsonCurrentMoments.localizationRate
  (min WilsonConditionalCenter.centerRate (WilsonKineticReference.factorDecayRate/256))
lemma sourceSpatialRate_pos : 0<sourceSpatialRate := by
  unfold sourceSpatialRate
  positivity [WilsonCurrentMoments.localizationRate_pos,WilsonConditionalCenter.centerRate_pos,WilsonKineticReference.factorDecayRate_pos]
lemma sourceSpatialRate_center : |sourceSpatialRate|≤WilsonConditionalCenter.centerRate := by
  rw [abs_of_pos sourceSpatialRate_pos]
  exact (min_le_right _ _).trans (min_le_left _ _)
lemma sourceSpatialRate_reference : |sourceSpatialRate|≤WilsonKineticReference.factorDecayRate/256 := by
  rw [abs_of_pos sourceSpatialRate_pos]
  exact (min_le_right _ _).trans (min_le_right _ _)
def sourceWeight (n : ℕ) (o i : RootIndex n) : ℝ := referenceWeight sourceSpatialRate n o i
def sourceWeightMass : ℝ := 49*exponentialVolumeBound 4 (2*sourceSpatialRate)
lemma sourceWeightMass_pos : 0<sourceWeightMass := by
  unfold sourceWeightMass
  have h:=WilsonKineticCalibration.exponentialVolumeBound_ge_one (mul_pos (by norm_num : (0:ℝ)<2) sourceSpatialRate_pos)
  positivity
lemma sourceWeight_mass_le (n : ℕ) (o : RootIndex n) : (∑i,(sourceWeight n o i)^2)≤sourceWeightMass := by
  have he (i : RootIndex n) : (sourceWeight n o i)^2=Real.exp (-(2*sourceSpatialRate)*dist (rootOrigin n o) (rootOrigin n i)) := by
    change (Real.exp (-sourceSpatialRate*dist (rootOrigin n o) (rootOrigin n i)))^2=_
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  exact WilsonConditionalCenter.root_weight_sum n o (mul_pos (by norm_num) sourceSpatialRate_pos)
lemma referenceForceBudget_nonneg : 0≤referenceForceBudget := by
  unfold referenceForceBudget WilsonKineticResponse.pairResponseBudget
  positivity [WilsonKineticReference.wilsonReserve_pos,WilsonKineticResponse.responseOrder_pos 2]
def sourceForceConstant : ℝ := 48+WilsonKineticResponse.sourceRate*referenceForceBudget

attribute [local irreducible] WilsonKineticResponse.sourceRate

lemma sourceForceConstant_pos : 0<sourceForceConstant := by
  unfold sourceForceConstant
  positivity [WilsonKineticResponse.sourceRate_pos,referenceForceBudget_nonneg]
def sourceCenterConstant : ℝ := (16*sourceForceConstant/WilsonComplementaryReserve.conditionalRate)*Real.sqrt sourceWeightMass
lemma sourceCenterConstant_pos : 0<sourceCenterConstant := by
  unfold sourceCenterConstant
  positivity [sourceForceConstant_pos,WilsonComplementaryReserve.conditionalRate_pos,sourceWeightMass_pos]

def centerFactor : ℝ := max 1 (max WilsonCurrentSpatial.centerConstant sourceCenterConstant)
def regularRadius : ℝ := enclosingRadius/(4*centerFactor)
lemma centerFactor_pos : 0<centerFactor := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
lemma regularRadius_pos : 0<regularRadius := by unfold regularRadius;positivity [enclosingRadius_pos,centerFactor_pos]
lemma regularRadius_le : regularRadius≤enclosingRadius := by
  apply (div_le_iff₀ (by positivity [centerFactor_pos] : 0<4*centerFactor)).mpr
  have h : (1:ℝ)≤centerFactor:=le_max_left _ _
  nlinarith only [mul_nonneg enclosingRadius_pos.le (sub_nonneg.mpr h),enclosingRadius_pos.le]
lemma center_budget {θ : ℝ} (hθ : θ≤regularRadius) :
    WilsonCurrentSpatial.centerConstant*θ≤enclosingRadius/4 := by
  have hc:=WilsonCurrentSpatial.centerConstant_pos
  have hC : WilsonCurrentSpatial.centerConstant≤centerFactor:=(le_max_left _ _).trans (le_max_right _ _)
  have h:=mul_le_mul_of_nonneg_left hθ hc.le
  apply h.trans
  unfold regularRadius
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
  have hd : 0<4*centerFactor:=by positivity [centerFactor_pos]
  have he : WilsonCurrentSpatial.centerConstant*(enclosingRadius/(4*centerFactor))*4=
      (WilsonCurrentSpatial.centerConstant*enclosingRadius)/centerFactor := by ring
  rw [he]
  apply (div_le_iff₀ centerFactor_pos).mpr
  nlinarith only [mul_nonneg enclosingRadius_pos.le (sub_nonneg.mpr hC)]

lemma enclosingRadius_le_quarter : enclosingRadius≤1/4 := by
  have hC : (1:ℝ)≤thresholdCoefficient:=le_max_left _ _
  have hs : (1:ℝ)≤Real.sqrt thresholdCoefficient:=by simpa using Real.sqrt_le_sqrt hC
  have hr:=min_le_right (centerGap/4608) (1/(4*Real.sqrt thresholdCoefficient))
  change enclosingRadius≤_ at hr
  have hh:=(le_div_iff₀ (by positivity [thresholdCoefficient_pos] : 0<4*Real.sqrt thresholdCoefficient)).mp hr
  nlinarith only [hh,mul_nonneg enclosingRadius_pos.le (sub_nonneg.mpr hs)]

def couplingThreshold (p : ℝ) : ℝ := max (2*thresholdCoefficient) ((p/regularRadius)^2)
lemma couplingThreshold_pos (p : ℝ) : 0<couplingThreshold p :=
  lt_of_lt_of_le (by positivity [thresholdCoefficient_pos]) (le_max_left _ _)
lemma thermal_radius_le {p β : ℝ} (hp : 0≤p) (hβ : couplingThreshold p≤β) :
    p/Real.sqrt β≤regularRadius := by
  have hβ0 : 0<β:=(couplingThreshold_pos p).trans_le hβ
  have hh : (p/regularRadius)^2≤β:=(le_max_right _ _).trans hβ
  have h:=Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq (div_nonneg hp regularRadius_pos.le)] at h
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hβ0)).mpr
  have hx:=(div_le_iff₀ regularRadius_pos).mp h
  linarith only [hx]

lemma auxiliary_dominates {p β : ℝ} (hp : 0≤p) (hβ : couplingThreshold p≤β) :
    p≤auxiliaryParameter β ∧ p/Real.sqrt β≤auxiliaryParameter β/Real.sqrt β := by
  have hβ0 : 0<β:=(couplingThreshold_pos p).trans_le hβ
  have hscale:=auxiliary_scale hβ0
  have hh : p/Real.sqrt β≤auxiliaryParameter β/Real.sqrt β := by
    rw [hscale]
    exact ((thermal_radius_le hp hβ).trans regularRadius_le).trans (by linarith [enclosingRadius_pos])
  exact ⟨(div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hβ0)).mp hh,hh⟩

/-- Fixed positive chart radius and explicit coupling floor put every actual
unsourced conditional minimum strictly inside the same chart. -/
theorem minimum_localization {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : couplingThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (B : Tangent n) (hB : B∈Metric.closedBall 0 enclosingRadius)
    (hmin : IsMinOn (hamiltonian R hn (α*R.β) V) (Metric.closedBall 0 enclosingRadius) B) :
    ‖B‖≤WilsonCurrentSpatial.centerConstant*(p/Real.sqrt R.β) := by
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have haux:=auxiliary_dominates hp hβ
  have hscale:=auxiliary_scale hβ0
  have hT:=auxiliary_threshold ((le_max_left _ _).trans hβ)
  have hθ : 0≤p/Real.sqrt R.β:=by positivity
  have hθr:=(thermal_radius_le hp hβ).trans regularRadius_le
  have hreg' : WilsonCovariantCommutator.Regular V (auxiliaryParameter R.β/Real.sqrt R.β):=
    fun x μ ν=>(hreg x μ ν).trans haux.2
  have hrwindow : enclosingRadius≤auxiliaryParameter R.β/Real.sqrt R.β:=by rw [hscale];linarith [enclosingRadius_pos]
  apply (pi_norm_le_iff_of_nonneg (by positivity [WilsonCurrentSpatial.centerConstant_pos])).mpr
  intro o
  have hh:=WilsonCurrentSpatial.minimum_bound (auxiliaryParameter_nonneg R.β) R hn hα4 hα8 V hbase
    (hparam.trans haux.1) hreg' hT.1 (hcutoff.trans haux.2) (hradius.trans haux.2)
    (fun i hi=>(hbext i hi).trans haux.2) enclosingRadius_pos.le hrwindow enclosingRadius_small
    hθ (hθr.trans (enclosingRadius_le_quarter.trans (by norm_num)))
    (show R.r≤p/Real.sqrt R.β by linarith [R.radius_pos]) hbext B hB hmin o
  exact hh

theorem exists_stationary_center {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : couplingThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β) :
    ∃b : Tangent n, ‖b‖≤WilsonCurrentSpatial.centerConstant*(p/Real.sqrt R.β) ∧
      ‖b‖≤enclosingRadius/4 ∧
      IsMinOn (hamiltonian R hn (α*R.β) V) (Metric.closedBall 0 enclosingRadius) b ∧
      fderiv ℝ (hamiltonian R hn (α*R.β) V) b=0 := by
  have hcont : ContinuousOn (hamiltonian R hn (α*R.β) V) (Metric.closedBall 0 enclosingRadius):=by
    intro B hB
    have hnB : ‖B‖<1:=(show ‖B‖≤enclosingRadius by simpa only [Metric.mem_closedBall,dist_zero_right] using hB).trans_lt
      (enclosingRadius_le_quarter.trans_lt (by norm_num))
    exact (WilsonCurrentSources.hamiltonian_smooth_at R hn _ V hbase B hnB).continuousAt.continuousWithinAt
  obtain ⟨b,hb,hmin⟩:=(isCompact_closedBall (0 : Tangent n) enclosingRadius).exists_isMinOn
    (show (Metric.closedBall (0 : Tangent n) enclosingRadius).Nonempty from ⟨0,by simpa using enclosingRadius_pos.le⟩) hcont
  have hloc:=minimum_localization hp R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius hbext b hb hmin
  have hmargin:=hloc.trans (center_budget (thermal_radius_le hp hβ))
  refine ⟨b,hloc,hmargin,hmin,?_⟩
  have hbint : b∈Metric.ball (0 : Tangent n) enclosingRadius:=by
    simp only [Metric.mem_ball,dist_zero_right]
    exact hmargin.trans_lt (by linarith [enclosingRadius_pos])
  exact (hmin.isLocalMin (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hbint) Metric.ball_subset_closedBall)).fderiv_eq_zero

/-- The fixed chart also has the previously proved source moment bound,
with one stationary center chosen before all reference indices and sources.
The value of the source at that center remains explicit. -/
theorem exists_center_sources {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : couplingThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β) :
    ∃b : Tangent n, ‖b‖≤WilsonCurrentSpatial.centerConstant*(p/Real.sqrt R.β) ∧
      ‖b‖≤enclosingRadius/4 ∧
      IsMinOn (hamiltonian R hn (α*R.β) V) (Metric.closedBall 0 enclosingRadius) b ∧
      fderiv ℝ (hamiltonian R hn (α*R.β) V) b=0 ∧
      ∀j (T : Finset (Plaquette 4 (doubleIndex n))),
      (∫B,Real.exp (WilsonKineticResponse.sourceRate*R.β*WilsonConditionalReference.referenceEnergy n j V T B)
      ∂((volume.restrict (Metric.closedBall 0 enclosingRadius)).tilted (fun B=>-hamiltonian R hn (α*R.β) V B)))≤
      Real.exp (WilsonKineticResponse.sourceRate*
        Real.exp (2*WilsonKineticResponse.sourceRate/WilsonCurrentReferenceSources.sourceKineticRate)*
          ((24/WilsonComplementaryReserve.conditionalRate*WilsonCurrentMoments.weightMass*WilsonReferenceMomentCost.anchorBudget)*(T.card:ℝ)+
            2*R.β*WilsonConditionalReference.referenceEnergy n j V T b)) := by
  obtain ⟨b,hloc,hmargin,hmin,hstat⟩:=exists_stationary_center hp R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius hbext
  refine ⟨b,hloc,hmargin,hmin,hstat,?_⟩
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have haux:=auxiliary_dominates hp hβ
  have hscale:=auxiliary_scale hβ0
  have hT:=auxiliary_threshold ((le_max_left _ _).trans hβ)
  have hreg' : WilsonCovariantCommutator.Regular V (auxiliaryParameter R.β/Real.sqrt R.β):=
    fun x μ ν=>(hreg x μ ν).trans haux.2
  have hb : ‖b‖≤enclosingRadius:=hmargin.trans (by linarith [enclosingRadius_pos])
  intro j T
  exact WilsonCurrentMinimumSources.reference_source_at_minimum
    (auxiliaryParameter_nonneg R.β) enclosingRadius_pos R hn hα4 hα8 V hbase
    (hparam.trans haux.1) hreg' hT.2 (hcutoff.trans haux.2) (hradius.trans haux.2)
    (fun i hi=>(hbext i hi).trans haux.2) (by rw [hscale]) enclosingRadius_small b hb hmin j T

lemma current_weighted_hessian {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : WilsonComplementaryReserve.thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (B A : Tangent n) {r : ℝ} (hr : 0≤r) (hrwindow : r≤p/Real.sqrt R.β)
    (hrsmall : r≤centerGap/2304) (hB : ∀i,‖B i‖≤r) (o : RootIndex n) :
    (WilsonComplementaryReserve.conditionalRate/4*R.β)*mass (scale (sourceWeight n o) A)≤
      fderiv ℝ (fderiv ℝ (hamiltonian R hn (α*R.β) V)) B A
        (scale (fun i=>(sourceWeight n o i)^2) A) := by
  exact WilsonCurrentMoments.weighted_hessian_at_rate sourceSpatialRate_pos.le (min_le_left _ _)
    hp R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius hb B A hr hrwindow hrsmall hB o


def currentSource (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B : Tangent n) : ℝ :=
  hamiltonian R hn s V B-t*R.β*referenceEnergy n j V T B
lemma currentSource_smooth (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B : Tangent n) (hB : ‖B‖<1) :
    ContDiffAt ℝ 2 (currentSource R hn s V j T t) B :=
  (WilsonCurrentSources.hamiltonian_smooth_at R hn s V hbase B hB).sub
    (((WilsonConditionalReference.contDiff_energy n j V T).of_le (by simp : (2:ℕ∞ω)≤ω)).contDiffAt.const_smul (t*R.β))

lemma source_probability (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) :
    IsProbabilityMeasure ((volume.restrict (Metric.closedBall 0 enclosingRadius)).tilted
      (fun B=>-currentSource R hn s V j T t B)) := by
  rw [LogConcave.volume_restrict_closedBall_eq_ball _ enclosingRadius_pos.ne']
  apply LogConcave.ball_tilted_probability _ enclosingRadius_pos
  intro B hB
  have hnB : ‖B‖<1:=(show ‖B‖≤enclosingRadius by simpa only [Metric.mem_closedBall,dist_zero_right] using hB).trans_lt
    (enclosingRadius_le_quarter.trans_lt (by norm_num))
  exact (currentSource_smooth R hn s V hbase j T t B hnB).continuousAt.continuousWithinAt

lemma currentSource_hessian (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B A C : Tangent n) (hB : ‖B‖<1) :
    fderiv ℝ (fderiv ℝ (currentSource R hn s V j T t)) B A C=
      fderiv ℝ (fderiv ℝ (hamiltonian R hn s V)) B A C-
        t*R.β*fderiv ℝ (fderiv ℝ (referenceEnergy n j V T)) B A C := by
  have hH:=WilsonCurrentSources.hamiltonian_smooth_at R hn s V hbase B hB
  have hF : ContDiffAt ℝ 2 (referenceEnergy n j V T) B:=
    ((WilsonConditionalReference.contDiff_energy n j V T).of_le (by simp)).contDiffAt
  have hh:=iteratedFDeriv_sub_apply hH (hF.const_smul (t*R.β))
  rw [iteratedFDeriv_const_smul_apply' (a:=t*R.β) hF] at hh
  have he:=congrArg (fun L : (Tangent n) [×2]→L[ℝ] ℝ=>L ![A,C]) hh
  simp only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] at he
  convert! he using 1

lemma currentSource_force {p t : ℝ} (hp : 0≤p) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα : 0≤α)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hθ1 : p/Real.sqrt R.β≤1) (hR : R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) :
    |fderiv ℝ (currentSource R hn (α*R.β) V j T t) 0 A|≤
      sourceForceConstant*R.β*(p/Real.sqrt R.β)*(∑i,‖A i‖) := by
  have hβ0 : 0≤R.β:=by linarith [R.coupling]
  have hθ : 0≤p/Real.sqrt R.β:=by positivity
  have hH:=(WilsonCurrentSources.hamiltonian_smooth_at R hn (α*R.β) V hbase 0 (by simp)).differentiableAt (by norm_num)
  have hF:=(WilsonConditionalReference.contDiff_energy n j V T).differentiable (by simp)
  have he : fderiv ℝ (currentSource R hn (α*R.β) V j T t) 0 A=
      fderiv ℝ (hamiltonian R hn (α*R.β) V) 0 A-t*R.β*fderiv ℝ (referenceEnergy n j V T) 0 A := by
    exact congrArg (fun L : Tangent n→L[ℝ]ℝ=>L A)
      ((hH.hasFDerivAt.sub (hF.differentiableAt.hasFDerivAt.const_mul (t*R.β))).fderiv)
  rw [he]
  have hprior:=WilsonCurrentForces.current_force_bound R hn (s:=α*R.β) (by positivity) V hbase hθ hθ1 hR hbext A
  have hsource:=WilsonConditionalReference.reference_force_bound n j V hθ
    (WilsonCurvedReserve.regular_plaquette_bound V _ hreg) T A
  have htβ : 0≤t*R.β:=mul_nonneg ht0 hβ0
  have hsum : 0≤∑i,‖A i‖:=sum_nonneg (fun _ _=>norm_nonneg _)
  have hsource':=mul_le_mul_of_nonneg_left hsource htβ
  rw [←abs_of_nonneg htβ,←abs_mul,abs_of_nonneg htβ] at hsource'
  have hb:=mul_le_mul_of_nonneg_right ht (mul_nonneg (mul_nonneg (mul_nonneg hβ0 referenceForceBudget_nonneg) hθ) hsum)
  have habs:=abs_sub (fderiv ℝ (hamiltonian R hn (α*R.β) V) 0 A) (t*R.β*fderiv ℝ (referenceEnergy n j V T) 0 A)
  unfold sourceForceConstant
  nlinarith only [hprior,hsource',hb,habs]

lemma currentSource_weighted_hessian {p t : ℝ} (hp : 0≤p) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : WilsonComplementaryReserve.thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (B A : Tangent n) {r : ℝ} (hr : 0≤r) (hrwindow : r≤p/Real.sqrt R.β)
    (hrsmall : r≤centerGap/2304) (hB : ∀i,‖B i‖≤r) (o : RootIndex n) :
    (WilsonComplementaryReserve.conditionalRate/16*R.β)*mass (scale (sourceWeight n o) A)≤
      fderiv ℝ (fderiv ℝ (currentSource R hn (α*R.β) V j T t)) B A
        (scale (fun i=>(sourceWeight n o i)^2) A) := by
  have hβ0 : 0≤R.β:=by linarith [R.coupling]
  have hw:=WilsonCurrentReferenceSources.thermal_window_le hp R hβ
  have hr1 : r<1:=(hrwindow.trans hw).trans_lt (by norm_num)
  have hnorm : ‖B‖<1:=((pi_norm_le_iff_of_nonneg hr).mpr hB).trans_lt hr1
  rw [currentSource_hessian R hn _ V hbase j T t B A _ hnorm]
  have hH:=current_weighted_hessian hp R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius hbext B A hr hrwindow hrsmall hB o
  have hF:=(abs_le.mp (WilsonConditionalReference.reference_weighted_hessian_bound n j V T B A
    (fun i=>(hB i).trans hr1.le) sourceSpatialRate_center sourceSpatialRate_reference o)).2
  change fderiv ℝ (fderiv ℝ (referenceEnergy n j V T)) B A
    (scale (fun i=>(sourceWeight n o i)^2) A)≤referenceWeightedHessianBudget*mass (scale (sourceWeight n o) A) at hF
  have hf:=mul_le_mul_of_nonneg_left hF (mul_nonneg ht0 hβ0)
  have hb:=WilsonCurrentReferenceSources.frozen_source_hessian_allowance
  have hwB:=mul_le_mul_of_nonneg_left WilsonConditionalReference.referenceWeightedHessianBudget_le WilsonKineticResponse.sourceRate_pos.le
  have htB:=mul_le_mul_of_nonneg_right ht WilsonConditionalReference.referenceWeightedHessianBudget_pos.le
  have hcoef : t*referenceWeightedHessianBudget≤3*WilsonComplementaryReserve.conditionalRate/16:=by nlinarith only [hb,hwB,htB]
  have hm : 0≤mass (scale (sourceWeight n o) A):=sum_nonneg (fun _ _=>sq_nonneg _)
  have he:=mul_le_mul_of_nonneg_right hcoef (mul_nonneg hβ0 hm)
  nlinarith only [hH,hf,he]

lemma source_center_budget {θ : ℝ} (hθ : θ≤regularRadius) :
    sourceCenterConstant*θ≤enclosingRadius/4 := by
  have hC : sourceCenterConstant≤centerFactor:=(le_max_right _ _).trans (le_max_right _ _)
  have h:=mul_le_mul_of_nonneg_left hθ sourceCenterConstant_pos.le
  apply h.trans
  unfold regularRadius
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
  have he : sourceCenterConstant*(enclosingRadius/(4*centerFactor))*4=
      (sourceCenterConstant*enclosingRadius)/centerFactor := by ring
  rw [he]
  apply (div_le_iff₀ centerFactor_pos).mpr
  nlinarith only [mul_nonneg enclosingRadius_pos.le (sub_nonneg.mpr hC)]

/-- Every source-tilted constrained minimum has a volume-independent
thermal displacement, at the unchanged structural source rate. -/
theorem source_minimum_localization {p t : ℝ} (hp : 0≤p) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : couplingThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (B : Tangent n) (hB : B∈Metric.closedBall 0 enclosingRadius)
    (hmin : IsMinOn (currentSource R hn (α*R.β) V j T t) (Metric.closedBall 0 enclosingRadius) B) :
    ‖B‖≤sourceCenterConstant*(p/Real.sqrt R.β) := by
  let H:=currentSource R hn (α*R.β) V j T t
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have hgapPos:=WilsonComplementaryReserve.conditionalRate_pos
  have hθ : 0≤p/Real.sqrt R.β:=by positivity
  have haux:=auxiliary_dominates hp hβ
  have hscale:=auxiliary_scale hβ0
  have hT:=auxiliary_threshold ((le_max_left _ _).trans hβ)
  have hreg' : WilsonCovariantCommutator.Regular V (auxiliaryParameter R.β/Real.sqrt R.β):=
    fun x μ ν=>(hreg x μ ν).trans haux.2
  have hrwindow : enclosingRadius≤auxiliaryParameter R.β/Real.sqrt R.β:=by rw [hscale];linarith [enclosingRadius_pos]
  have hBB (i : RootIndex n) : ‖B i‖≤enclosingRadius:=
    (norm_le_pi_norm B i).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using hB)
  have htB (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (i : RootIndex n) : ‖(u • B) i‖≤enclosingRadius:=by
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (hBB i)
  have hnB (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : ‖u • B‖<1:=
    ((pi_norm_le_iff_of_nonneg enclosingRadius_pos.le).mpr (htB u hu)).trans_lt
      (enclosingRadius_le_quarter.trans_lt (by norm_num))
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg sourceCenterConstant_pos.le hθ)).mpr
  intro o
  have hw (i : RootIndex n) : 0≤sourceWeight n o i:=(Real.exp_pos _).le
  have hw1 (i : RootIndex n) : sourceWeight n o i≤1:=Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr sourceSpatialRate_pos.le) dist_nonneg)
  have hgrad:=weighted_gradient_lower H (sourceWeight n o) B
    (fun u hu=>currentSource_smooth R hn _ V hbase j T t _ (hnB u hu))
    (fun u hu=>currentSource_weighted_hessian (auxiliaryParameter_nonneg R.β) ht0 ht
      R hn hα4 hα8 V hbase (hparam.trans haux.1) hreg' hT.2
      (hcutoff.trans haux.2) (hradius.trans haux.2) (fun i hi=>(hbext i hi).trans haux.2)
      j T (u • B) B enclosingRadius_pos.le hrwindow enclosingRadius_small (htB u hu) o)
  have hforce : |fderiv ℝ H 0 (scale (fun i=>(sourceWeight n o i)^2) B)|≤
      (sourceForceConstant*R.β*(p/Real.sqrt R.β))*∑i,(sourceWeight n o i)^2*‖B i‖:=by
    have hh:=currentSource_force hp ht0 ht R hn (show 0≤α by linarith) V hbase hreg
      (((thermal_radius_le hp hβ).trans regularRadius_le).trans (enclosingRadius_le_quarter.trans (by norm_num)))
      (show R.r≤p/Real.sqrt R.β by linarith [R.radius_pos]) hbext j T
      (scale (fun i=>(sourceWeight n o i)^2) B)
    simpa only [scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (sourceWeight n o _))] using hh
  have hstat:=weighted_stationary_of_isMinOn_closedBall H (sourceWeight n o) B
    enclosingRadius_pos.le hw hw1 hB hmin
    ((currentSource_smooth R hn _ V hbase j T t B (by simpa using hnB 1 (by simp))).differentiableAt (by norm_num))
  have hm:=mass_le_of_weighted_stationary H (sourceWeight n o) B
    (show 0<WilsonComplementaryReserve.conditionalRate/16*R.β by positivity) hw hgrad hforce hstat
  have hsingle : ‖B o‖^2≤mass (scale (sourceWeight n o) B):=by
    have hh:=single_le_sum (fun i (_ : i∈(univ : Finset (RootIndex n)))=>sq_nonneg ‖scale (sourceWeight n o) B i‖) (mem_univ o)
    simpa only [mass,scale,sourceWeight,referenceWeight,localWeight,dist_self,mul_zero,Real.exp_zero,one_smul] using hh
  have hh : (WilsonComplementaryReserve.conditionalRate/16*R.β)^2*‖B o‖^2≤
      (sourceForceConstant*R.β*(p/Real.sqrt R.β))^2*sourceWeightMass:=
    (mul_le_mul_of_nonneg_left hsingle (sq_nonneg _)).trans
      (hm.trans (mul_le_mul_of_nonneg_left (sourceWeight_mass_le n o) (sq_nonneg _)))
  have hcancel : WilsonComplementaryReserve.conditionalRate^2*‖B o‖^2≤
      (16*sourceForceConstant*(p/Real.sqrt R.β))^2*sourceWeightMass:=by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hβ0)).mp
    nlinarith only [hh]
  have he : (WilsonComplementaryReserve.conditionalRate*(sourceCenterConstant*(p/Real.sqrt R.β)))^2=
      (16*sourceForceConstant*(p/Real.sqrt R.β))^2*sourceWeightMass:=by
    unfold sourceCenterConstant
    field_simp [hgapPos.ne']
    rw [Real.sq_sqrt sourceWeightMass_pos.le]
    ring
  have hh' : (WilsonComplementaryReserve.conditionalRate*‖B o‖)^2≤
      (WilsonComplementaryReserve.conditionalRate*(sourceCenterConstant*(p/Real.sqrt R.β)))^2:=by
    rw [he,mul_pow]
    exact hcancel
  have hx:=(sq_le_sq₀ (mul_nonneg hgapPos.le (norm_nonneg _))
    (mul_nonneg hgapPos.le (mul_nonneg sourceCenterConstant_pos.le hθ))).mp hh'
  exact (mul_le_mul_iff_right₀ hgapPos).mp hx

theorem exists_source_center {p t : ℝ} (hp : 0≤p) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : couplingThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    ∃b : Tangent n, ‖b‖≤sourceCenterConstant*(p/Real.sqrt R.β) ∧
      ‖b‖≤enclosingRadius/4 ∧
      IsMinOn (currentSource R hn (α*R.β) V j T t) (Metric.closedBall 0 enclosingRadius) b ∧
      fderiv ℝ (currentSource R hn (α*R.β) V j T t) b=0 := by
  have hcont : ContinuousOn (currentSource R hn (α*R.β) V j T t) (Metric.closedBall 0 enclosingRadius):=by
    intro B hB
    have hnB : ‖B‖<1:=(show ‖B‖≤enclosingRadius by simpa only [Metric.mem_closedBall,dist_zero_right] using hB).trans_lt
      (enclosingRadius_le_quarter.trans_lt (by norm_num))
    exact (currentSource_smooth R hn _ V hbase j T t B hnB).continuousAt.continuousWithinAt
  obtain ⟨b,hb,hmin⟩:=(isCompact_closedBall (0 : Tangent n) enclosingRadius).exists_isMinOn
    (show (Metric.closedBall (0 : Tangent n) enclosingRadius).Nonempty from ⟨0,by simpa using enclosingRadius_pos.le⟩) hcont
  have hloc:=source_minimum_localization hp ht0 ht R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius hbext j T b hb hmin
  have hmargin:=hloc.trans (source_center_budget (thermal_radius_le hp hβ))
  refine ⟨b,hloc,hmargin,hmin,?_⟩
  have hbint : b∈Metric.ball (0 : Tangent n) enclosingRadius:=by
    simp only [Metric.mem_ball,dist_zero_right]
    exact hmargin.trans_lt (by linarith [enclosingRadius_pos])
  exact (hmin.isLocalMin (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hbint) Metric.ball_subset_closedBall)).fderiv_eq_zero

/-- Thermal fluctuations around each actual sourced minimum, under the
same normalized source-tilted measure on the fixed chart. -/
theorem source_coordinate_moment {p t : ℝ} (hp : 0≤p) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : couplingThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (b : Tangent n) (hb : ‖b‖≤enclosingRadius)
    (hmin : IsMinOn (currentSource R hn (α*R.β) V j T t) (Metric.closedBall 0 enclosingRadius) b)
    (o : RootIndex n) :
    (∫B,‖B o-b o‖^2 ∂((volume.restrict (Metric.closedBall 0 enclosingRadius)).tilted
      (fun B=>-currentSource R hn (α*R.β) V j T t B)))≤
        (48/(WilsonComplementaryReserve.conditionalRate*R.β))*sourceWeightMass := by
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have haux:=auxiliary_dominates hp hβ
  have hscale:=auxiliary_scale hβ0
  have hT:=auxiliary_threshold ((le_max_left _ _).trans hβ)
  have hreg' : WilsonCovariantCommutator.Regular V (auxiliaryParameter R.β/Real.sqrt R.β):=
    fun x μ ν=>(hreg x μ ν).trans haux.2
  have hrwindow : enclosingRadius≤auxiliaryParameter R.β/Real.sqrt R.β:=by rw [hscale];linarith [enclosingRadius_pos]
  have hs (i : RootIndex n) : 0≤sourceWeight n o i:=(Real.exp_pos _).le
  have hs1 (i : RootIndex n) : sourceWeight n o i≤1:=Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr sourceSpatialRate_pos.le) dist_nonneg)
  have hself : sourceWeight n o o=1:=by simp [sourceWeight,referenceWeight,localWeight]
  have h:=CompactGibbsMinima.block_coordinate_moment_at_min enclosingRadius_pos
    (enclosingRadius_le_quarter.trans_lt (by norm_num : (1/4:ℝ)<1))
    (show 0<WilsonComplementaryReserve.conditionalRate/16*R.β by positivity [WilsonComplementaryReserve.conditionalRate_pos])
    (currentSource R hn (α*R.β) V j T t)
    (fun B hB=>currentSource_smooth R hn _ V hbase j T t B hB)
    b hb hmin (sourceWeight n o) hs hs1 o hself
    (fun B hB A=>currentSource_weighted_hessian (auxiliaryParameter_nonneg R.β) ht0 ht
      R hn hα4 hα8 V hbase (hparam.trans haux.1) hreg' hT.2
      (hcutoff.trans haux.2) (hradius.trans haux.2) (fun i hi=>(hbext i hi).trans haux.2)
      j T B A enclosingRadius_pos.le hrwindow enclosingRadius_small
      (fun i=>(norm_le_pi_norm B i).trans hB) o)
  have hc : (Fintype.card (Fin 3):ℝ)/(WilsonComplementaryReserve.conditionalRate/16*R.β)=
      48/(WilsonComplementaryReserve.conditionalRate*R.β):=by norm_num;ring
  rw [hc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sourceWeight_mass_le n o)
    (by positivity [WilsonComplementaryReserve.conditionalRate_pos]))

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentChartMargin
