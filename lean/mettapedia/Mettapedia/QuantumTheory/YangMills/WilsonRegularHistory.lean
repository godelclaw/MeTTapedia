/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegularCurrent

/-!
# The regular prior inside the coupled Wilson history

The primitive logarithmic conditional density equals the original Wilson
weight times its normalized kernel and logarithmic Haar Jacobian, divided
by the explicit vacuum kernel constant. On the half-cutoff chart this
identifies `outputRatio` with a ratio of raw primitive partition functions.
The region and exterior stay fixed throughout this identity.

`normalized_joint_marginal` identifies the next root density with the
normalized marginal of that actual regular fiber, retaining both kernels.
No gauge invariance of the restricted prior is assumed.

Separately, `full_two_step_rooted` rewrites the unconditioned two-step
Wilson marginal density as its two root-Haar integrals, at arbitrary real kernel
widths. Gauge reduction uses the full invariant generated prior before
partitioning the root variables into regular and bad regions. It does not
assert that a restricted component is independently gauge invariant.

The regular-fiber identity is exact. Estimating the connected bad regions,
reintegrating exteriors, and paying local sourced normalizers remain
analytic obligations; this identity is not a full-Haar signed reserve.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset MeasureTheory Set Filter
open scoped Classical Quaternion InnerProductSpace Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularHistory
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonAveragedRooted
open SU2WilsonAveragedLaplace SU2WilsonAveragedSmallFieldHessian
open WilsonRegularCovariance WilsonRegularOutput SU2HaarLaplace
open Mettapedia.ProbabilityTheory.LogConcave

lemma primitive_density (n : ℕ) (β α : ℝ) (V : Field n) (B : Tangent n)
    (hB : B∈logDomain (RootIndex n)) :
    Real.exp (-WilsonConditionalCenter.hamiltonian n β α V B)=
      productJacobian B*SU2WilsonAveragedBlock.wilsonDensity n β (rootedChart n V B)*
        density n (α*β) (V,rootedChart n V B)/
          (SU2WilsonAveragedKernel.rho (α*β) (1:ℍ) 1)^linkCount n 0 := by
  have h:=exp_neg_fixedLogHamiltonian (n:=n) (j:=0) β α V B hB
  change Real.exp (-WilsonConditionalCenter.hamiltonian n β α V B)=
    productJacobian B*Real.exp (-historyCost n 0 β α (V,rootedChart n V B)) at h
  rw [exp_neg_historyCost] at h
  change _=productJacobian B*(SU2WilsonAveragedBlock.wilsonDensity n β (rootedChart n V B)*
    density n (α*β) (V,rootedChart n V B)/_) at h
  rw [h]
  ring

def rawDensity (R : Chart) (V : Field R.n) (B : WilsonRegularOutput.Space R) : ℝ :=
  productJacobian (coordinates R B)*SU2WilsonAveragedBlock.wilsonDensity R.n R.β
    (rootedChart R.n R.retained (coordinates R B))*
      density R.n (R.α*R.β) (V,rootedChart R.n R.retained (coordinates R B))

def rawPartition (R : Chart) (V : Field R.n) : ℝ :=
  ∫B,rawDensity R V B ∂chartReference R

lemma coordinates_logDomain (R : Chart) (hr : R.r≤R.cutoff/2)
    (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2) (B : WilsonRegularOutput.Space R) :
    coordinates R B∈logDomain (RootIndex R.n) := by
  have hnorm:=coordinates_bound R (by linarith [R.cutoff_pos]) hr hb B
  have hc : R.cutoff≤1/132:=R.cutoff_le.trans WilsonConvexCompletion.completionRadius_le
  intro i _
  change ‖coordinates R B i-0‖<Real.pi
  rw [sub_zero]
  exact (norm_le_pi_norm _ i).trans_lt (hnorm.trans_lt (by linarith [Real.two_le_pi]))

lemma rawDensity_pos (R : Chart) (hr : R.r≤R.cutoff/2)
    (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2) (V : Field R.n) (B : WilsonRegularOutput.Space R) :
    0<rawDensity R V B :=
  mul_pos (mul_pos (productJacobian_pos (coordinates_logDomain R hr hb B))
    (wilsonDensity_pos _ _ _)) (density_pos _ _ _)

lemma outputRatio_rawPartition (R : Chart) (hr : R.r≤R.cutoff/2)
    (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2) (V : Field R.n) :
    outputRatio R V=rawPartition R V/rawPartition R R.retained := by
  rw [outputRatio_primitive_integral R hr hb]
  let c:=(SU2WilsonAveragedKernel.rho (R.α*R.β) (1:ℍ) 1)^linkCount R.n 0
  have hc : c≠0:=(pow_pos (SU2WilsonAveragedKernel.rho_pos _ _ _) _).ne'
  have he (B : WilsonRegularOutput.Space R) := primitive_density R.n R.β R.α R.retained (coordinates R B)
    (coordinates_logDomain R hr hb B)
  simp_rw [show ∀B : WilsonRegularOutput.Space R,
    Real.exp (-WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained (coordinates R B))=
      rawDensity R R.retained B/c from he]
  have hnum (B : WilsonRegularOutput.Space R) : rawDensity R R.retained B/c*
      (WilsonGeneratedFisher.productDensity (R.α*R.β) (centers R B) V/
        WilsonGeneratedFisher.productDensity (R.α*R.β) (centers R B) R.retained)=rawDensity R V B/c := by
    have hd:=(density_pos R.n (R.α*R.β) (R.retained,rootedChart R.n R.retained (coordinates R B))).ne'
    change rawDensity R R.retained B/c*
      (density R.n (R.α*R.β) (V,rootedChart R.n R.retained (coordinates R B))/
        density R.n (R.α*R.β) (R.retained,rootedChart R.n R.retained (coordinates R B)))=_
    unfold rawDensity
    field_simp
  simp_rw [hnum]
  rw [integral_div,integral_div]
  change (rawPartition R V/c)/(rawPartition R R.retained/c)=_
  exact div_div_div_cancel_right₀ hc _ _

lemma continuous_rawDensity (R : Chart) (V : Field R.n) : Continuous (rawDensity R V) := by
  have hJ : Continuous (fun X : Tangent R.n=>productJacobian X) := by
    unfold productJacobian
    fun_prop
  have hU : Continuous (fun B : WilsonRegularOutput.Space R=>rootedChart R.n R.retained (coordinates R B)) :=
    (continuous_rootedSection R.n R.retained).comp
      (continuous_pi (fun i=>continuous_expChart.comp ((continuous_apply i).comp (continuous_coordinates R))))
  exact ((hJ.comp (continuous_coordinates R)).mul
    ((SU2WilsonAveragedBlock.wilsonDensity R.n R.β).continuous.comp hU)).mul
      ((density R.n (R.α*R.β)).continuous.comp (continuous_const.prodMk hU))

lemma rawPartition_pos (R : Chart) (hr : R.r≤R.cutoff/2)
    (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2) (V : Field R.n) :
    0<rawPartition R V := by
  let : IsProbabilityMeasure (closedBallProbability (E:=Vector) R.r) :=
    closedBallProbability_probability R.radius_pos
  let : IsProbabilityMeasure (chartReference R) := by unfold chartReference; infer_instance
  exact WilsonBlockElimination.partition_pos (chartReference R)
    ⟨rawDensity R V,continuous_rawDensity R V⟩ (rawDensity_pos R hr hb V)

private lemma cast_apply {n m : ℕ} (h : n=m) (F : C(Field n,ℝ))
    (U : Field m) : (h ▸ F) U=F (h.symm ▸ U) := by
  subst m
  rfl

/-- Both actual kernels remain in this joint density. The first input
region and exterior are fixed, and its logarithmic Haar Jacobian remains. -/
def jointWeight (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) (u : RootConfig n) (B : WilsonRegularOutput.Space R) : ℝ :=
  rawDensity R (hn.symm ▸ rootedSection n V u) B*density n s (V,rootedSection n V u)

lemma jointWeight_marginal (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (hr : R.r≤R.cutoff/2) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2)
    (s : ℝ) (V : Field n) (u : RootConfig n) :
    (∫B,jointWeight R hn s V u B ∂chartReference R)=
      rawPartition R R.retained*WilsonRegularCurrent.rootWeight R hn s V u := by
  unfold jointWeight
  rw [integral_mul_const]
  change rawPartition R (hn.symm ▸ rootedSection n V u)*_=_
  change _=rawPartition R R.retained*((hn ▸ outputRatio R) (rootedSection n V u)*_)
  rw [cast_apply,outputRatio_rawPartition R hr hb]
  field_simp [(rawPartition_pos R hr hb R.retained).ne']

lemma jointWeight_normalizer (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (hr : R.r≤R.cutoff/2) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2)
    (s : ℝ) (V : Field n) :
    (∫u : RootConfig n,∫B,jointWeight R hn s V u B ∂chartReference R)=
      rawPartition R R.retained*WilsonRegularCurrent.normalizer R hn s V := by
  simp_rw [jointWeight_marginal R hn hr hb]
  exact integral_const_mul _ _

/-- The normalized root density is the exact marginal of the coupled
regular fiber; no invariance of the restricted first prior is assumed. -/
theorem normalized_joint_marginal (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (hr : R.r≤R.cutoff/2) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2)
    (s : ℝ) (V : Field n) (u : RootConfig n) :
    (∫B,jointWeight R hn s V u B ∂chartReference R)/
      (∫v : RootConfig n,∫B,jointWeight R hn s V v B ∂chartReference R)=
        WilsonRegularCurrent.rootWeight R hn s V u/WilsonRegularCurrent.normalizer R hn s V := by
  rw [jointWeight_marginal R hn hr hb,jointWeight_normalizer R hn hr hb]
  exact mul_div_mul_left _ _ (rawPartition_pos R hr hb R.retained).ne'

/-- Gauge reduction is applied to the full Wilson joint law before any
regular or bad partition of its root variables. Kernel widths may differ. -/
theorem full_two_step_rooted (n : ℕ) (β s t : ℝ) (V : Field n) :
    coarseDensity n t (coarseDensity (doubleIndex n) s
      (SU2WilsonAveragedBlock.wilsonDensity (doubleIndex n) β)) V=
      ∫u : RootConfig n,∫v : RootConfig (doubleIndex n),
        SU2WilsonAveragedBlock.wilsonDensity (doubleIndex n) β
          (rootedSection (doubleIndex n) (referenceLift V) v)*
        density (doubleIndex n) s
          (rootedSection n V u,rootedSection (doubleIndex n) (referenceLift V) v)*
        density n t (V,rootedSection n V u) := by
  have hW : ∀g U,SU2WilsonAveragedBlock.wilsonDensity (doubleIndex n) β
      (WilsonDyadicGeometry.gaugeAct g U)=SU2WilsonAveragedBlock.wilsonDensity (doubleIndex n) β U := by
    intro g U
    exact SU2WilsonAssembly.ScaleTwo.fineDensity_gauge _ _ g U
  rw [SU2WilsonAveragedRootedHistory.coarseDensity_eq_noise _ _ _
    (SU2WilsonAveragedGauge.coarseDensity_gauge _ _ _ hW)]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [SU2WilsonAveragedRootedHistory.coarseDensity_eq_noise_reference _ _ _ hW
    (rootedSection n V u) (referenceLift V),integral_mul_const]

end Mettapedia.QuantumTheory.YangMills.WilsonRegularHistory
