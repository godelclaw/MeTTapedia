/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.CompactGibbsMinima
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentMoments

/-!
# Current Wilson sources centered at actual constrained minima

The normalized current law is unchanged. Its constrained minimum may be
on the product-ball boundary. Centering there removes the reference-force
square from the local thermal moment bound. The actual nonlinear source
value at that minimum remains an explicit classical cost.

For lambda the complementary conditional rate, W the summable spatial
weight mass, and A the reference anchor budget, the coordinate moment is
E|B_o-b_o|^2 <= 12 W/(beta lambda). The unchanged source rate sigma obeys
E exp(sigma beta E_T) <= exp(sigma exp(2sigma/q_s)
  (24 W A/lambda card(T) + 2 beta E_T(b))).
The center exists before the reference index and source set. Constants
precede volume, coupling, retained fields and exterior data.

All first-prior and regular-chart hypotheses remain explicit. Neither
payment of the classical minimum cost, full-Haar reconstruction nor
arbitrary-history preservation is inferred from this centered estimate.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
open Finset Set MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentMinimumSources
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonAveragedBlock
open SU2WilsonAveragedRooted SU2WilsonAveragedSmallFieldHessian WilsonDyadicGeometry
open WilsonRegularCovariance WilsonRegularCurrent WilsonCurrentChart
open WilsonConditionalCenter (centerGap centerGap_pos)
open WilsonCurrentMoments (weight weightMass weightMass_pos weight_mass_le localizationRate_pos)
open WilsonConditionalReference WilsonReferenceMomentCost
open Mettapedia.ProbabilityTheory LogConcave LocalConvexity CompactGibbsMinima

/-- The local quadratic source remainder can be centered at any actual
chart field; the coefficients keep the same ordered connector supports. -/
lemma value_remainder_at (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b A : Tangent n)
    (hseg : ∀t∈Icc (0:ℝ) 1,∀i,‖(b+t • A) i‖≤1) :
    |referenceEnergy n j V T (b+A)-referenceEnergy n j V T b-
      fderiv ℝ (referenceEnergy n j V T) b A|≤coordinateCost n j T (fun i=>‖A i‖^2) := by
  exact quadratic_taylor_remainder_le (referenceEnergy n j V T) b A
    (coordinateCost_nonneg n j T (fun i=>sq_nonneg ‖A i‖))
    (fun t ht=>((contDiff_energy n j V T).of_le (by simp : (2:ℕ∞ω)≤ω)).contDiffAt)
    (fun t ht=>hessian_local n j V T _ A (hseg t ht))

lemma energy_le_at_add_local (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) {r : ℝ} (hr : 3*r≤1)
    (b B : Tangent n) (hb : ‖b‖≤r) (hB : ‖B‖≤r) :
    referenceEnergy n j V T B≤2*referenceEnergy n j V T b+
      2*coordinateCost n j T (fun i=>‖B i-b i‖^2) := by
  have hbm : ‖b-(B-b)‖≤3*r := by
    have h1:=norm_sub_le b (B-b)
    have h2:=norm_sub_le B b
    linarith only [h1,h2,hb,hB]
  have hseg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : RootIndex n) :
      ‖(b+t • (B-b)) i‖≤1 :=
    (norm_le_pi_norm _ i).trans ((LogConcave.norm_affine_segment_le hb hB ht).trans
      (by linarith [norm_nonneg b]))
  have hseg' (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : RootIndex n) :
      ‖(b+t • (-(B-b))) i‖≤1 := by
    have he : -(B-b)=(b-(B-b))-b := by abel
    rw [he]
    exact (norm_le_pi_norm _ i).trans
      ((LogConcave.norm_affine_segment_le (show ‖b‖≤3*r by linarith [norm_nonneg b]) hbm ht).trans hr)
  have hp:=(abs_le.mp (value_remainder_at n j V T b (B-b) hseg)).2
  have hm:=(abs_le.mp (value_remainder_at n j V T b (-(B-b)) hseg')).2
  simp only [add_sub_cancel,Pi.sub_apply,Pi.neg_apply,norm_neg,map_neg] at hp hm
  have hn:=WilsonKineticReference.energy_nonneg j T (rootedChart n V (b+(-(B-b))))
  change 0≤referenceEnergy n j V T (b+(-(B-b))) at hn
  linarith only [hp,hm,hn]

theorem mean_energy_at_center_le (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (H : Tangent n→ℝ)
    {r c : ℝ} (hr : 0<r) (hr1 : 3*r≤1) (hc : 0≤c)
    (hH : ContinuousOn H (Metric.closedBall 0 r)) (b : Tangent n) (hb : ‖b‖≤r)
    (hm : ∀i,(∫B,‖B i-b i‖^2 ∂((volume.restrict (Metric.closedBall 0 r)).tilted
      (fun B=>-H B)))≤c) :
    (∫B,referenceEnergy n j V T B ∂((volume.restrict (Metric.closedBall 0 r)).tilted
      (fun B=>-H B)))≤2*referenceEnergy n j V T b+2*anchorBudget*c*(T.card:ℝ) := by
  let μ:=(volume.restrict (Metric.closedBall (0 : Tangent n) r)).tilted (fun B=>-H B)
  have hprob : IsProbabilityMeasure μ:=by
    dsimp only [μ]
    rw [LogConcave.volume_restrict_closedBall_eq_ball _ hr.ne']
    exact LogConcave.ball_tilted_probability _ hr hH
  have hK:=isCompact_closedBall (0 : Tangent n) r
  have hi (i : RootIndex n) : Integrable (fun B : Tangent n=>‖B i-b i‖^2) μ:=
    (LogConcave.memLp_tilted_compact volume (fun B=>-H B) _ (by fun_prop) hK 1).integrable le_rfl
  have hcost : Integrable (fun B : Tangent n=>coordinateCost n j T (fun i=>‖B i-b i‖^2)) μ:=
    (LogConcave.memLp_tilted_compact volume (fun B=>-H B) _
      (by unfold coordinateCost;fun_prop) hK 1).integrable le_rfl
  have he : Integrable (referenceEnergy n j V T) μ:=
    (LogConcave.memLp_tilted_compact volume (fun B=>-H B) _
      (contDiff_energy n j V T).continuous hK 1).integrable le_rfl
  have hbnd : (∫B,referenceEnergy n j V T B ∂μ)≤
      ∫B,2*referenceEnergy n j V T b+2*coordinateCost n j T (fun i=>‖B i-b i‖^2) ∂μ:=by
    apply integral_mono_ae he ((integrable_const _).add (hcost.const_mul _))
    apply (tilted_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with B hB
    exact energy_le_at_add_local n j V T hr1 b B hb
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hB)
  have hcostb : (∫B,coordinateCost n j T (fun i=>‖B i-b i‖^2) ∂μ)≤anchorBudget*c*(T.card:ℝ):=by
    have heq : (∫B,coordinateCost n j T (fun i=>‖B i-b i‖^2) ∂μ)=
        coordinateCost n j T (fun i=>∫B,‖B i-b i‖^2 ∂μ) := by
      exact integral_cost_of_integrable n j T μ (fun B i=>‖B i-b i‖^2) hi
    rw [heq]
    exact (coordinateCost_mono n j T hm).trans (coordinateCost_const_le n j T hc)
  rw [integral_add (integrable_const _) (hcost.const_mul _),integral_const_mul] at hbnd
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hbnd
  simp only [integral_const_mul] at hbnd
  nlinarith only [hbnd,hcostb]

theorem coordinate_second_moment_at_min {p r : ℝ} (hp : 0≤p) (hr : 0<r)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : WilsonComplementaryReserve.thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (hrwindow : r≤p/Real.sqrt R.β) (hrsmall : r≤centerGap/2304) (b : Tangent n) (hb0 : ‖b‖≤r)
    (hmin : IsMinOn (hamiltonian R hn (α*R.β) V) (Metric.closedBall 0 r) b)
    (o : RootIndex n) :
    (∫B,‖B o-b o‖^2 ∂((volume.restrict (Metric.closedBall 0 r)).tilted
      (fun B=>-hamiltonian R hn (α*R.β) V B)))≤
        (12/(WilsonComplementaryReserve.conditionalRate*R.β))*weightMass := by
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have hw:=WilsonCurrentReferenceSources.thermal_window_le hp R hβ
  have hr1 : r<1:=hrwindow.trans_lt (hw.trans_lt (by norm_num))
  have hs (i : RootIndex n) : 0≤weight n o i:=(Real.exp_pos _).le
  have hs1 (i : RootIndex n) : weight n o i≤1:=Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr localizationRate_pos.le) dist_nonneg)
  have hself : weight n o o=1:=by simp [weight]
  have h:=block_coordinate_moment_at_min hr hr1
    (show 0<WilsonComplementaryReserve.conditionalRate/4*R.β by positivity [WilsonComplementaryReserve.conditionalRate_pos])
    (hamiltonian R hn (α*R.β) V)
    (fun B hB=>WilsonCurrentSources.hamiltonian_smooth_at R hn _ V hbase B hB)
    b hb0 hmin (weight n o) hs hs1 o hself
    (fun B hB A=>WilsonCurrentMoments.weighted_hessian hp R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius hb
      B A hr.le hrwindow hrsmall (fun i=>(norm_le_pi_norm B i).trans hB) o)
  have hc : (Fintype.card (Fin 3):ℝ)/(WilsonComplementaryReserve.conditionalRate/4*R.β)=
      12/(WilsonComplementaryReserve.conditionalRate*R.β):=by norm_num;ring
  rw [hc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (weight_mass_le n o)
    (by positivity [WilsonComplementaryReserve.conditionalRate_pos]))

attribute [local irreducible] WilsonKineticResponse.sourceRate in
theorem reference_source_at_minimum {p r : ℝ} (hp : 0≤p) (hr : 0<r)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : WilsonComplementaryReserve.thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (hrwindow : 2*r≤p/Real.sqrt R.β) (hrsmall : r≤centerGap/2304)
    (b : Tangent n) (hb0 : ‖b‖≤r)
    (hmin : IsMinOn (hamiltonian R hn (α*R.β) V) (Metric.closedBall 0 r) b)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫B,Real.exp (WilsonKineticResponse.sourceRate*R.β*referenceEnergy n j V T B)
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-hamiltonian R hn (α*R.β) V B)))≤
      Real.exp (WilsonKineticResponse.sourceRate*
        Real.exp (2*WilsonKineticResponse.sourceRate/WilsonCurrentReferenceSources.sourceKineticRate)*
          ((24/WilsonComplementaryReserve.conditionalRate*weightMass*anchorBudget)*(T.card:ℝ)+
            2*R.β*referenceEnergy n j V T b)) := by
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have hl:=WilsonComplementaryReserve.conditionalRate_pos
  have hw:=WilsonCurrentReferenceSources.thermal_window_le hp R hβ
  have hr1 : r<1:=by linarith
  have hr3 : 3*r≤1:=by linarith
  have hcont : ContinuousOn (hamiltonian R hn (α*R.β) V) (Metric.closedBall 0 r):=by
    intro B hB
    exact (WilsonCurrentSources.hamiltonian_smooth_at R hn _ V hbase B
      ((show ‖B‖≤r by simpa only [Metric.mem_closedBall,dist_zero_right] using hB).trans_lt hr1)).continuousAt.continuousWithinAt
  have hm:=mean_energy_at_center_le n j V T (hamiltonian R hn (α*R.β) V) hr hr3
    (show 0≤12/(WilsonComplementaryReserve.conditionalRate*R.β)*weightMass by positivity [weightMass_pos])
    hcont b hb0 (fun o=>coordinate_second_moment_at_min hp hr R hn hα4 hα8 V hbase
      hparam hreg hβ hcutoff hradius hb (show r≤p/Real.sqrt R.β by linarith) hrsmall b hb0 hmin o)
  apply (WilsonCurrentMoments.reference_source_from_mean hp hr R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius hb
    hrwindow j T).trans (Real.exp_le_exp.mpr _)
  have hh:=mul_le_mul_of_nonneg_left hm
    (show 0≤WilsonKineticResponse.sourceRate*R.β*
      Real.exp (2*WilsonKineticResponse.sourceRate/WilsonCurrentReferenceSources.sourceKineticRate)
      by positivity [WilsonKineticResponse.sourceRate_pos])
  convert! hh using 1
  field_simp
  <;> ring

/-- One actual unsourced center works for every selected source and reference index. -/
theorem exists_current_center_sources {p r : ℝ} (hp : 0≤p) (hr : 0<r)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : WilsonComplementaryReserve.thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (hrwindow : 2*r≤p/Real.sqrt R.β) (hrsmall : r≤centerGap/2304) :
    ∃b∈Metric.closedBall (0 : Tangent n) r,
      IsMinOn (hamiltonian R hn (α*R.β) V) (Metric.closedBall 0 r) b ∧
      ∀j (T : Finset (Plaquette 4 (doubleIndex n))),
      (∫B,Real.exp (WilsonKineticResponse.sourceRate*R.β*referenceEnergy n j V T B)
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-hamiltonian R hn (α*R.β) V B)))≤
      Real.exp (WilsonKineticResponse.sourceRate*
        Real.exp (2*WilsonKineticResponse.sourceRate/WilsonCurrentReferenceSources.sourceKineticRate)*
          ((24/WilsonComplementaryReserve.conditionalRate*weightMass*anchorBudget)*(T.card:ℝ)+
            2*R.β*referenceEnergy n j V T b)) := by
  have hw:=WilsonCurrentReferenceSources.thermal_window_le hp R hβ
  have hr1 : r<1:=by linarith
  have hcont : ContinuousOn (hamiltonian R hn (α*R.β) V) (Metric.closedBall 0 r):=by
    intro B hB
    exact (WilsonCurrentSources.hamiltonian_smooth_at R hn _ V hbase B
      ((show ‖B‖≤r by simpa only [Metric.mem_closedBall,dist_zero_right] using hB).trans_lt hr1)).continuousAt.continuousWithinAt
  obtain ⟨b,hb0,hmin⟩:=(isCompact_closedBall (0 : Tangent n) r).exists_isMinOn
    (show (Metric.closedBall (0 : Tangent n) r).Nonempty from ⟨0,by simpa using hr.le⟩) hcont
  refine ⟨b,hb0,hmin,?_⟩
  intro j T
  exact reference_source_at_minimum hp hr R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius hb
    hrwindow hrsmall b (by simpa only [Metric.mem_closedBall,dist_zero_right] using hb0) hmin j T

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentMinimumSources
