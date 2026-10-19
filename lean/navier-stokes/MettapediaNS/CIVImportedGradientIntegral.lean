import MettapediaNS.CIVImportedSuitableGradient
import MettapediaNS.CIVImportedEndpoint

/-!
# The actual Dirichlet integral in the imported regularity criterion

The physical sum of squares is the imported `spatialGradientSq`, with no
norm-equivalence loss. Genuine local L2 control justifies conversion from
the real integral to the nonnegative integral. The terminal time slice
is null, so its assigned values supply no regularity premise.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVImportedGradientIntegral

open MeasureTheory Set Filter
open CKN CKN.Foundation.Parabolic
open CIVCoordinateGradient CIVInnerBallGradient CIVWeakCoordinateGradient
open CIVImportedSuitableGradient CIVImportedEndpoint
open _root_.NavierStokes.ProblemStatement (VelocityField)
open scoped ContDiff Topology ENNReal

/-- Real physical decay supplies the precise nonnegative Dirichlet integral
used by the imported local criterion, for the same weak gradient. -/
theorem native_decay_of_real_cylinder_decay
    {u : ParabolicPoint → Vec3} {D : ParabolicPoint → Fin 3 → Vec3}
    {a ρ : ℝ} (ha : a < 0) (hρ : 0 < ρ)
    (hD : MemLp D 2 (volume.restrict (coordinateBall ρ ×ˢ Ioo a 0)))
    (hdecay : Tendsto (fun ℓ : ℝ => ℓ⁻¹ *
      ∫ z in coordinateBall ℓ ×ˢ Ioc (-(ℓ ^ 2)) 0,
        ∑ i : Fin 3, ∑ j : Fin 3, D z i j ^ 2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ℓ : ℝ => (ENNReal.ofReal ℓ)⁻¹ *
      ∫⁻ z in vec3Ball (0 : Vec3) ℓ ×ˢ Ioo (-(ℓ ^ 2)) 0,
        ENNReal.ofReal (spatialGradientSq u D z)) (𝓝[>] 0) (𝓝 0) := by
  have hn : Tendsto (fun ℓ : ℝ => ENNReal.ofReal (ℓ⁻¹ *
      ∫ z in coordinateBall ℓ ×ˢ Ioc (-(ℓ ^ 2)) 0,
        ∑ i : Fin 3, ∑ j : Fin 3, D z i j ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hdecay
  have hrad : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ℓ < ρ :=
    (eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds
  have htime : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, a < -(ℓ ^ 2) := by
    have hc : ContinuousAt (fun ℓ : ℝ => -(ℓ ^ 2)) 0 := (continuousAt_id.pow 2).neg
    have ht : Tendsto (fun ℓ : ℝ => -(ℓ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ht.eventually (eventually_gt_nhds ha)
  apply hn.congr'
  filter_upwards [hrad, htime, self_mem_nhdsWithin] with ℓ hℓ ht hpos
  have hsub : coordinateBall ℓ ×ˢ Ioo (-(ℓ ^ 2)) 0 ⊆
      coordinateBall ρ ×ˢ Ioo a 0 := by
    rintro ⟨x, t⟩ ⟨hx, htx, ht0⟩
    exact ⟨lt_trans hx hℓ, ht.trans htx, ht0⟩
  have hlarge : IntegrableOn (fun z : Vec3 × ℝ => ∑ i : Fin 3, ∑ j : Fin 3, D z i j ^ 2)
      (coordinateBall ρ ×ˢ Ioo a 0) := density_integrable_of_memLp_two hD
  have hi := hlarge.mono_set hsub
  have hnn : 0 ≤ᵐ[volume.restrict (coordinateBall ℓ ×ˢ Ioo (-(ℓ ^ 2)) 0)]
      (fun z : Vec3 × ℝ => ∑ i : Fin 3, ∑ j : Fin 3, D z i j ^ 2) :=
    Filter.Eventually.of_forall (fun z => Finset.sum_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (D z i j))))
  have hball : coordinateBall ℓ = vec3Ball 0 ℓ := by
    ext x
    simp [coordinateBall, vec3Ball, vec3EuclideanNorm]
  rw [coordinate_cylinder_top_integral]
  change ENNReal.ofReal (ℓ⁻¹ * ∫ z in coordinateBall ℓ ×ˢ Ioo (-(ℓ ^ 2)) 0,
    ∑ i : Fin 3, ∑ j : Fin 3, D z i j ^ 2) = _
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), ENNReal.ofReal_inv_of_pos hpos,
    ofReal_integral_eq_lintegral_ofReal hi hnn]
  simp only [hball, spatialGradientSq]

/-- The same suitable original fluid supplies native gradient decay from
its physical ball-energy estimate. Terminal energy remains explicit. -/
theorem original_suitable_native_gradient_decay
    {u : VelocityField} {a₀ a r ρ q : ℝ}
    {D : ParabolicPoint → Fin 3 → Vec3} {p : ParabolicPoint → ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a₀ 0 r))
    (ha₀ : a₀ < a) (ha : -1 < a) (ha0 : a < 0)
    (hρ : 0 < ρ) (hρr : ρ < r) (hρ1 : ρ < 1)
    (hsol : CKN.IsSuitableWeakSolution (vec3Ball 0 1) (Ioo (-1) 0) q
      (fun z => coordinateVelocity (fun y => u (z.2, y)) z.1) D p 0)
    (henergy : CIV.GlobalEnergyClass
      (fun z => coordinateVelocity (fun y => u (z.2, y)) z.1) D p)
    (hdecay : Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ t in Ioo (-(ℓ ^ 2)) 0,
      ballEnergy (fun y => u (t, y)) ℓ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ℓ : ℝ => (ENNReal.ofReal ℓ)⁻¹ *
      ∫⁻ z in vec3Ball (0 : Vec3) ℓ ×ˢ Ioo (-(ℓ ^ 2)) 0,
        ENNReal.ofReal (spatialGradientSq
          (fun z => coordinateVelocity (fun y => u (z.2, y)) z.1) D z))
      (𝓝[>] 0) (𝓝 0) := by
  exact native_decay_of_real_cylinder_decay ha0 hρ
    (suitable_late_gradient_memLp hsol henergy hρ hρ1 ha ha0)
    (original_suitable_cylinder_decay hu ha₀ ha ha0 hρ hρr hρ1 hsol henergy hdecay)

/-- Physical original-fluid decay closes the imported criterion. No estimate
for an angular average is substituted for this fluid's gradient. -/
theorem original_suitable_bounded_of_ball_decay
    {u : VelocityField} {a₀ a r ρ : ℝ}
    {D : ParabolicPoint → Fin 3 → Vec3} {p : ParabolicPoint → ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a₀ 0 r))
    (ha₀ : a₀ < a) (ha : -1 < a) (ha0 : a < 0)
    (hρ : 0 < ρ) (hρr : ρ < r) (hρ1 : ρ < 1)
    (hsol : CKN.IsSuitableWeakSolution (vec3Ball 0 1) (Ioo (-1) 0) 3
      (fun z => coordinateVelocity (fun y => u (z.2, y)) z.1) D p 0)
    (henergy : CIV.GlobalEnergyClass
      (fun z => coordinateVelocity (fun y => u (z.2, y)) z.1) D p)
    (hcont : ContinuousOn (fun z : Vec3 × ℝ =>
      coordinateVelocity (fun y => u (z.2, y)) z.1) CIV.unitCylinder)
    (hdecay : Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ t in Ioo (-(ℓ ^ 2)) 0,
      ballEnergy (fun y => u (t, y)) ℓ) (𝓝[>] 0) (𝓝 0)) :
    CIV.IsBoundedNear
      (fun z => coordinateVelocity (fun y => u (z.2, y)) z.1) 0 := by
  exact original_unforced_bounded_of_gradient_decay _ D p hsol henergy hcont
    (original_suitable_native_gradient_decay hu ha₀ ha ha0 hρ hρr hρ1 hsol henergy hdecay)

/-- The imported conclusion is a bound on the original physical velocity
on an actual backward cylinder. Its terminal slice is excluded. -/
theorem physical_bound_of_coordinate_bound (u : VelocityField)
    (h : CIV.IsBoundedNear
      (fun z => coordinateVelocity (fun y => u (z.2, y)) z.1) 0) :
    ∃ ℓ M : ℝ, 0 < ℓ ∧
      ∀ q ∈ CIVLocalCutoff.cylinder (-(ℓ ^ 2)) 0 ℓ, ‖u q‖ ≤ M := by
  obtain ⟨ℓ, M, hℓ, hb⟩ := h
  refine ⟨ℓ, M, hℓ, ?_⟩
  intro q hq
  have hball : coordinateBall ℓ = vec3Ball 0 ℓ := by
    ext x
    simp [coordinateBall, vec3Ball, vec3EuclideanNorm]
  have hx : spatialChart q.2 ∈ vec3Ball 0 ℓ := by
    rw [← hball]
    change q.2 ∈ spatialChart ⁻¹' coordinateBall ℓ
    rw [spatialChart_preimage_ball]
    exact hq.2
  have hm := hb (spatialChart q.2) hx q.1 hq.1
  rw [vec3EuclideanNorm_eq_l2] at hm
  exact hm

end Mettapedia.FluidDynamics.NavierStokes.CIVImportedGradientIntegral
