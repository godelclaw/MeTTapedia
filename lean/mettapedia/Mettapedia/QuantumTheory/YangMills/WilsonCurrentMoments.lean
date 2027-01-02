/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.CompactGibbsForcing
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentReferenceSources
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentSpatial
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceMomentCost

/-!
# Local moments of the generated Wilson conditional

The actual next conditional product-ball law has a volume-independent
thermal second-moment bound plus an explicit spatially weighted cost of
its generated-prior force. The reference field need not be stationary;
no interior minimum or zero boundary flux is assumed. Both normalized
kernels, the generated prior and Haar contacts remain in the Hamiltonian.
For lambda the complementary conditional rate, eta the posterior locality
rate, K the current Hessian row budget, set
rho = min(eta/2, eta*lambda/(4*K)) and W = 49*exponentialVolumeBound(4,2*rho).
Then E|B_o|^2 <= 24*W/(lambda*beta) plus the weighted force square divided
by (lambda*beta/4)^2. All constants precede volume and retained fields.

The positive reference source is bounded at its unchanged structural rate
by a fixed thermal entropy per selected anchor plus `retainedCost`: twice
beta times the retained reference energy, and a local weighted square of
the actual generated-prior force. Neither contribution is assumed small.

The prior is the specified first regular integral, not an arbitrary history.
Full-Haar interface reconstruction, payment of retained costs and their
preservation under repeated integration remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512
open Finset Set MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentMoments
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonAveragedBlock
open SU2WilsonAveragedRooted SU2WilsonAveragedSmallFieldHessian WilsonDyadicGeometry
open WilsonRegularCovariance WilsonRegularCurrent WilsonCurrentChart WilsonCurrentForces
open SU2WilsonAveragedConditionalLocality (rootOrigin)
open WilsonConditionalCenter (centerGap centerGap_pos)
open WilsonCurrentSpatial (rowBudget rowBudget_pos entryBudget entryBudget_pos hessian_decay majorant_weighted_row)
open Mettapedia.ProbabilityTheory LogConcave LocalConvexity CompactGibbsForcing
def localizationRate : ℝ := min (WilsonPosteriorSpatial.spatialRate/2)
  (WilsonPosteriorSpatial.spatialRate*WilsonComplementaryReserve.conditionalRate/(4*rowBudget))

lemma localizationRate_pos : 0<localizationRate := by
  unfold localizationRate
  exact lt_min (half_pos WilsonPosteriorSpatial.spatialRate_pos)
    (by positivity [WilsonPosteriorSpatial.spatialRate_pos,WilsonComplementaryReserve.conditionalRate_pos,rowBudget_pos])

lemma localizationRate_le : localizationRate≤WilsonPosteriorSpatial.spatialRate := by
  exact (min_le_left _ _).trans (by linarith [WilsonPosteriorSpatial.spatialRate_pos])

lemma localizationRate_budget :
    (localizationRate/WilsonPosteriorSpatial.spatialRate)*rowBudget≤WilsonComplementaryReserve.conditionalRate/4 := by
  have h:=min_le_right (WilsonPosteriorSpatial.spatialRate/2)
    (WilsonPosteriorSpatial.spatialRate*WilsonComplementaryReserve.conditionalRate/(4*rowBudget))
  change localizationRate≤_ at h
  have hh:=(le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) rowBudget_pos)).mp h
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ WilsonPosteriorSpatial.spatialRate_pos).mpr
  nlinarith only [hh]

def weight (n : ℕ) (o i : RootIndex n) : ℝ :=
  Real.exp (-localizationRate*dist (rootOrigin n o) (rootOrigin n i))

def weightMass : ℝ := 49*exponentialVolumeBound 4 (2*localizationRate)

lemma weightMass_pos : 0<weightMass := by
  unfold weightMass
  have h:=WilsonKineticCalibration.exponentialVolumeBound_ge_one (mul_pos (by norm_num : (0:ℝ)<2) localizationRate_pos)
  positivity

lemma weight_mass_le (n : ℕ) (o : RootIndex n) : (∑i,(weight n o i)^2)≤weightMass := by
  have he (d : ℝ) : (Real.exp (-localizationRate*d))^2=Real.exp (-(2*localizationRate)*d) := by
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [weight,he]
  exact WilsonConditionalCenter.root_weight_sum n o (mul_pos (by norm_num) localizationRate_pos)

/-- The existing curved counting gap remains positive after spatial
localization of the actual current conditional. -/
theorem weighted_hessian_at_rate {η : ℝ} (hη0 : 0≤η) (hη : η≤localizationRate)
    {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : WilsonComplementaryReserve.thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (B A : Tangent n) {r : ℝ} (hr : 0≤r) (hrwindow : r≤p/Real.sqrt R.β)
    (hrsmall : r≤centerGap/2304) (hB : ∀i,‖B i‖≤r) (o : RootIndex n) :
    (WilsonComplementaryReserve.conditionalRate/4*R.β)*mass (scale (WilsonConditionalReference.referenceWeight η n o) A)≤
      fderiv ℝ (fderiv ℝ (hamiltonian R hn (α*R.β) V)) B A
        (scale (fun i=>WilsonConditionalReference.referenceWeight η n o i^2) A) := by
  have hηle:=hη.trans localizationRate_le
  have hηbudget : (η/WilsonPosteriorSpatial.spatialRate)*rowBudget≤WilsonComplementaryReserve.conditionalRate/4 :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hη WilsonPosteriorSpatial.spatialRate_pos.le) rowBudget_pos.le).trans localizationRate_budget

  let : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
  let D:=fderiv ℝ (fderiv ℝ (hamiltonian R hn (α*R.β) V)) B
  let a (i k : RootIndex n):=R.β*entryBudget*Real.exp (-(2*WilsonPosteriorSpatial.spatialRate)*dist (rootOrigin n i) (rootOrigin n k))
  have hβ0 : 0≤R.β:=by linarith [R.coupling]
  have hw:=WilsonCurrentReferenceSources.thermal_window_le hp R hβ
  have hB' (i : RootIndex n):= (hB i).trans hrwindow
  have hr66:=hrwindow.trans hw
  have hbb (i : RootIndex R.n) (hi : i∉R.region) : ‖R.exterior i‖≤1:=
    (hb i hi).trans (hw.trans (by norm_num))
  have hR : 2*R.r≤1:=hradius.trans (hw.trans (by norm_num))
  have hrow (i : RootIndex n) : (∑k,a i k*Real.exp (WilsonPosteriorSpatial.spatialRate*dist i k))≤R.β*rowBudget:=
    majorant_weighted_row n R.β hβ0 i
  have hcol (k : RootIndex n) : (∑i,a i k*Real.exp (WilsonPosteriorSpatial.spatialRate*dist i k))≤R.β*rowBudget := by
    simpa only [a,dist_comm] using hrow k
  have hgap:=WilsonCurrentReferenceSources.hamiltonian_curvature_lower hp R hn hα4 hα8 V hbase
    hparam hreg hβ hcutoff hradius hb B (scale (WilsonConditionalReference.referenceWeight η n o) A) hB'
  have hh:=ExponentialHessianLocalization.weighted_coercivity D a o A
    hη0 WilsonPosteriorSpatial.spatialRate_pos hηle
    (fun i k=>by dsimp only [a];positivity [entryBudget_pos]) hrow hcol
    (fun i k=>hessian_decay R hn (by linarith) hα8 V hbase B hr hr66 hrsmall hB hR hbb i k (A i) (A k)) hgap
  change (WilsonComplementaryReserve.conditionalRate/2*R.β-
    (η/WilsonPosteriorSpatial.spatialRate)*(R.β*rowBudget))*mass (scale (WilsonConditionalReference.referenceWeight η n o) A)≤_
    at hh
  have hbudget:=mul_le_mul_of_nonneg_right hηbudget hβ0
  have hcoef : WilsonComplementaryReserve.conditionalRate/4*R.β≤
      WilsonComplementaryReserve.conditionalRate/2*R.β-
        (η/WilsonPosteriorSpatial.spatialRate)*(R.β*rowBudget) := by nlinarith only [hbudget]
  have hnorm : ‖B‖<1 := ((pi_norm_le_iff_of_nonneg hr).mpr hB).trans_lt (hr66.trans_lt (by norm_num))
  have hsym:=(WilsonCurrentSources.hamiltonian_smooth_at R hn (α*R.β) V hbase B hnorm).isSymmSndFDerivAt (by norm_num)
  rw [hsym.eq] at hh
  exact (mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg (fun _ _=>sq_nonneg _))).trans hh


/-- The default spatial rate for the local moment bound. -/
theorem weighted_hessian {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : WilsonComplementaryReserve.thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (B A : Tangent n) {r : ℝ} (hr : 0≤r) (hrwindow : r≤p/Real.sqrt R.β)
    (hrsmall : r≤centerGap/2304) (hB : ∀i,‖B i‖≤r) (o : RootIndex n) :
    (WilsonComplementaryReserve.conditionalRate/4*R.β)*mass (scale (weight n o) A)≤
      fderiv ℝ (fderiv ℝ (hamiltonian R hn (α*R.β) V)) B A
        (scale (fun i=>(weight n o i)^2) A) := by
  exact weighted_hessian_at_rate localizationRate_pos.le le_rfl hp R hn hα4 hα8 V hbase
    hparam hreg hβ hcutoff hradius hb B A hr hrwindow hrsmall hB o

/-- The remaining force is the actual generated-prior derivative. -/
theorem coordinate_second_moment {p r : ℝ} (hp : 0≤p) (hr : 0<r)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : WilsonComplementaryReserve.thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (hrwindow : r≤p/Real.sqrt R.β) (hrsmall : r≤centerGap/2304) (o : RootIndex n) :
    (∫B,‖B o‖^2 ∂((volume.restrict (Metric.closedBall 0 r)).tilted
      (fun B=>-hamiltonian R hn (α*R.β) V B)))≤
      (24/(WilsonComplementaryReserve.conditionalRate*R.β))*weightMass+
        (∑i,(weight n o i)^2*(blockForce (hamiltonian R hn (α*R.β) V) i)^2)/
          (WilsonComplementaryReserve.conditionalRate/4*R.β)^2 := by
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have hw:=WilsonCurrentReferenceSources.thermal_window_le hp R hβ
  have hr1 : r<1:=hrwindow.trans_lt (hw.trans_lt (by norm_num))
  have hs (i : RootIndex n) : 0≤weight n o i:=(Real.exp_pos _).le
  have hs1 (i : RootIndex n) : weight n o i≤1:=Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr localizationRate_pos.le) dist_nonneg)
  have hself : weight n o o=1:=by simp [weight]
  have h:=block_coordinate_second_moment hr hr1
    (show 0<WilsonComplementaryReserve.conditionalRate/4*R.β by positivity [WilsonComplementaryReserve.conditionalRate_pos])
    (hamiltonian R hn (α*R.β) V)
    (fun B hB=>WilsonCurrentSources.hamiltonian_smooth_at R hn _ V hbase B hB)
    (weight n o) hs hs1 o hself
    (fun B hB A=>weighted_hessian hp R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius hb
      B A hr.le hrwindow hrsmall (fun i=>(norm_le_pi_norm B i).trans hB) o)
  have hc : (2*(Fintype.card (Fin 3):ℝ))/(WilsonComplementaryReserve.conditionalRate/4*R.β)=
      24/(WilsonComplementaryReserve.conditionalRate*R.β):=by norm_num;ring
  rw [hc] at h
  have hcpos : 0≤24/(WilsonComplementaryReserve.conditionalRate*R.β):=by positivity [WilsonComplementaryReserve.conditionalRate_pos]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (weight_mass_le n o) hcpos) le_rfl)

lemma actual_force_bound (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    {s r₁ : ℝ} (hs : 0≤s) (hr₁ : 0≤r₁) (hr₁1 : r₁≤1)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hR : R.r≤r₁) (hb : ∀i∉R.region,‖R.exterior i‖≤r₁) (i : RootIndex n) :
    blockForce (hamiltonian R hn s V) i≤48*R.β*r₁ := by
  have hβ0 : 0≤R.β:=by linarith [R.coupling]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  have h:=current_force_bound R hn hs V hbase hr₁ hr₁1 hR hb (Pi.single i A)
  have he : (∑k,‖(Pi.single i A : Tangent n) k‖)=‖A‖:=by
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro k hk hki
      rw [Pi.single_eq_of_ne hki,norm_zero]
    · intro hi
      exact (hi (mem_univ i)).elim
  rw [he] at h
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply,Real.norm_eq_abs] using h


/-- The local thermal moment and the exact spatial force cost. -/
def momentProfile (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (α : ℝ) (V : Field n) (o : RootIndex n) : ℝ :=
  (24/(WilsonComplementaryReserve.conditionalRate*R.β))*weightMass+
    (∑i,(weight n o i)^2*(blockForce (hamiltonian R hn (α*R.β) V) i)^2)/
      (WilsonComplementaryReserve.conditionalRate/4*R.β)^2

/-- An actual current reference expectation with no unknown conditional mean.
The retained reference and generated force costs remain explicit. -/
theorem reference_mean_bound {p r : ℝ} (hp : 0≤p) (hr : 0<r)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : WilsonComplementaryReserve.thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (hrwindow : r≤p/Real.sqrt R.β) (hrsmall : r≤centerGap/2304)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫B,WilsonConditionalReference.referenceEnergy n j V T B
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-hamiltonian R hn (α*R.β) V B)))≤
      2*WilsonConditionalReference.referenceEnergy n j V T 0+
        2*WilsonReferenceMomentCost.coordinateCost n j T (momentProfile R hn α V) := by
  have hw:=WilsonCurrentReferenceSources.thermal_window_le hp R hβ
  have hr1 : r<1:=hrwindow.trans_lt (hw.trans_lt (by norm_num))
  have hcont : ContinuousOn (hamiltonian R hn (α*R.β) V) (Metric.closedBall 0 r):=by
    intro B hB
    have hnB : ‖B‖≤r:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hB
    exact (WilsonCurrentSources.hamiltonian_smooth_at R hn _ V hbase B (hnB.trans_lt hr1)).continuousAt.continuousWithinAt
  exact WilsonReferenceMomentCost.mean_energy_le n j V T _ hr hr1.le hcont (momentProfile R hn α V)
    (fun i=>coordinate_second_moment hp hr R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius hb hrwindow hrsmall i)

attribute [local irreducible] WilsonKineticResponse.sourceRate

/-- A fresh exponential source bound at the unchanged structural rate.
The actual uncentered source mean remains explicit. -/
theorem reference_source_from_mean {p r : ℝ} (hp : 0≤p) (hr : 0<r)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : WilsonComplementaryReserve.thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (hrwindow : 2*r≤p/Real.sqrt R.β)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫B,Real.exp (WilsonKineticResponse.sourceRate*R.β*WilsonConditionalReference.referenceEnergy n j V T B)
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-hamiltonian R hn (α*R.β) V B)))≤
      Real.exp (WilsonKineticResponse.sourceRate*R.β*
        Real.exp (2*WilsonKineticResponse.sourceRate/WilsonCurrentReferenceSources.sourceKineticRate)*
          (∫B,WilsonConditionalReference.referenceEnergy n j V T B
            ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-hamiltonian R hn (α*R.β) V B)))) := by
  let H:=hamiltonian R hn (α*R.β) V
  let F:=WilsonConditionalReference.referenceEnergy n j V T
  let q:=WilsonCurrentReferenceSources.sourceKineticRate
  let σ:=WilsonKineticResponse.sourceRate
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have hq : 0<q:=WilsonCurrentReferenceSources.sourceKineticRate_pos
  have hσ : 0<σ:=WilsonKineticResponse.sourceRate_pos
  have hw:=WilsonCurrentReferenceSources.thermal_window_le hp R hβ
  have hr1 : 2*r<1:=hrwindow.trans_lt (hw.trans_lt (by norm_num))
  have hH (B : Tangent n) (hB : ‖B‖<1) : ContDiffAt ℝ 2 H B:=
    WilsonCurrentSources.hamiltonian_smooth_at R hn _ V hbase B hB
  have hcont : ContinuousOn H (Metric.closedBall 0 r):=by
    intro B hB
    have hnB : ‖B‖≤r:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hB
    exact (hH B (by linarith)).continuousAt.continuousWithinAt
  have hvar (t : ℝ) (ht : t∈Icc 0 (σ*R.β)) :=
    WilsonCurvatureSource.referenceEnergy_variance_of_kinetic n j V T hr hr1 (mul_pos hβ0 hq)
      (fun B=>H B-t*F B)
      (fun B hB=>(hH B hB).sub (contDiffAt_const.mul
        ((WilsonConditionalReference.contDiff_energy n j V T).of_le (by simp)).contDiffAt))
      (fun B hB A=>by
        apply WilsonCurrentReferenceSources.frozen_tilted_kinetic hβ0 ht.1 ht.2 n j V T H B A
          (hH B (hB.trans_lt hr1))
          (fun i=>(norm_le_pi_norm B i).trans (hB.trans hr1.le))
        have hbi (i : RootIndex n) : ‖B i‖≤p/Real.sqrt R.β:=
          (norm_le_pi_norm B i).trans (hB.trans hrwindow)
        have hg:=WilsonCurrentReferenceSources.hamiltonian_curvature_lower hp R hn hα4 hα8 V
          hbase hparam hreg hβ hcutoff hradius hb B A hbi
        convert! hg using 1
        unfold mass SU2HaarLaplace.coordinateMass
        ring)
  have hm:=WilsonCurvatureSource.chart_exp_moment_of_variance hr H F hcont
    (WilsonConditionalReference.contDiff_energy n j V T).continuous
    (fun B=>WilsonKineticReference.energy_nonneg j T (rootedChart n V B))
    (show 0≤2/(R.β*q) by positivity) (mul_nonneg hσ.le hβ0.le) hvar
  have hrate : (2/(R.β*q))*(σ*R.β)=2*σ/q:=by field_simp
  rw [hrate] at hm
  exact hm

/-- The explicit reference-force specialization of the fresh source bound. -/
theorem reference_source_bound {p r : ℝ} (hp : 0≤p) (hr : 0<r)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : WilsonComplementaryReserve.thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (hrwindow : 2*r≤p/Real.sqrt R.β) (hrsmall : r≤centerGap/2304)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫B,Real.exp (WilsonKineticResponse.sourceRate*R.β*WilsonConditionalReference.referenceEnergy n j V T B)
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-hamiltonian R hn (α*R.β) V B)))≤
      Real.exp (WilsonKineticResponse.sourceRate*R.β*
        Real.exp (2*WilsonKineticResponse.sourceRate/WilsonCurrentReferenceSources.sourceKineticRate)*
          (2*WilsonConditionalReference.referenceEnergy n j V T 0+
            2*WilsonReferenceMomentCost.coordinateCost n j T (momentProfile R hn α V))) := by
  apply (reference_source_from_mean hp hr R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius hb
    hrwindow j T).trans (Real.exp_le_exp.mpr _)
  exact mul_le_mul_of_nonneg_left
    (reference_mean_bound hp hr R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius hb
      (show r≤p/Real.sqrt R.β by linarith) hrsmall j T)
    (by positivity [WilsonKineticResponse.sourceRate_pos,R.coupling])

/-- Squared actual reference force localized around one root. -/
def forceSquare (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (α : ℝ) (V : Field n) (o : RootIndex n) : ℝ :=
  ∑i,(weight n o i)^2*(blockForce (hamiltonian R hn (α*R.β) V) i)^2

/-- Thermal entropy coefficient fixed before coupling, volume and retained data. -/
def thermalBudget : ℝ:=48/WilsonComplementaryReserve.conditionalRate*
  weightMass*WilsonReferenceMomentCost.anchorBudget

lemma thermalBudget_pos : 0<thermalBudget:=by
  unfold thermalBudget
  positivity [WilsonComplementaryReserve.conditionalRate_pos,weightMass_pos,WilsonReferenceMomentCost.anchorBudget_pos]

/-- Retained curvature and generated-prior force have not been charged to
constant entropy. This is the explicit remaining one-step payment. -/
def retainedCost (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (α : ℝ) (V : Field n) (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) : ℝ :=
  2*R.β*WilsonConditionalReference.referenceEnergy n j V T 0+
    (32/(R.β*WilsonComplementaryReserve.conditionalRate^2))*
      WilsonReferenceMomentCost.coordinateCost n j T (forceSquare R hn α V)

lemma profile_cost_bound (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (α : ℝ) (V : Field n) (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    R.β*(2*WilsonConditionalReference.referenceEnergy n j V T 0+
      2*WilsonReferenceMomentCost.coordinateCost n j T (momentProfile R hn α V))≤
        thermalBudget*(T.card:ℝ)+retainedCost R hn α V j T := by
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have hl:=WilsonComplementaryReserve.conditionalRate_pos
  let c:=24/(WilsonComplementaryReserve.conditionalRate*R.β)*weightMass
  let a:=1/(WilsonComplementaryReserve.conditionalRate/4*R.β)^2
  have he : momentProfile R hn α V=fun i=>c+a*forceSquare R hn α V i:=by
    funext i
    unfold momentProfile forceSquare c a
    ring
  rw [he,WilsonReferenceMomentCost.coordinateCost_add,
    WilsonReferenceMomentCost.coordinateCost_mul n j T (forceSquare R hn α V) a]
  have hC:=WilsonReferenceMomentCost.coordinateCost_const_le n j T (a:=c) (by dsimp only [c];positivity [weightMass_pos])
  calc
    _≤R.β*(2*WilsonConditionalReference.referenceEnergy n j V T 0+
        2*(WilsonReferenceMomentCost.anchorBudget*c*(T.card:ℝ)+
          a*WilsonReferenceMomentCost.coordinateCost n j T (forceSquare R hn α V))):=by
      apply mul_le_mul_of_nonneg_left _ hβ0.le
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left (add_le_add hC le_rfl) (show (0:ℝ)≤2 by norm_num)
    _=_:=by
      dsimp only [c,a]
      unfold thermalBudget retainedCost
      field_simp
      <;> ring

/-- The normalized fixed-rate source is bounded by constant selected-anchor
entropy and explicit retained curvature/force costs, all under the actual law. -/
theorem reference_source_with_retained_cost {p r : ℝ} (hp : 0≤p) (hr : 0<r)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : WilsonComplementaryReserve.thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (hrwindow : 2*r≤p/Real.sqrt R.β) (hrsmall : r≤centerGap/2304)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫B,Real.exp (WilsonKineticResponse.sourceRate*R.β*WilsonConditionalReference.referenceEnergy n j V T B)
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-hamiltonian R hn (α*R.β) V B)))≤
      Real.exp (WilsonKineticResponse.sourceRate*
        Real.exp (2*WilsonKineticResponse.sourceRate/WilsonCurrentReferenceSources.sourceKineticRate)*
          (thermalBudget*(T.card:ℝ)+retainedCost R hn α V j T)) := by
  apply (reference_source_bound hp hr R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius hb
    hrwindow hrsmall j T).trans
  apply Real.exp_le_exp.mpr
  have h:=mul_le_mul_of_nonneg_left (profile_cost_bound R hn α V j T)
    (show 0≤WilsonKineticResponse.sourceRate*Real.exp
      (2*WilsonKineticResponse.sourceRate/WilsonCurrentReferenceSources.sourceKineticRate) by positivity [WilsonKineticResponse.sourceRate_pos])
  convert! h using 1 <;> ring

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentMoments
