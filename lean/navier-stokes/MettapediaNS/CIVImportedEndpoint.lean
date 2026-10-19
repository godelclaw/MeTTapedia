import CKN.Foundation.Euclidean.CZInputs
import CIV.Regularity.SingularGradientLimsup
import CIV.Regularity.RegularSphereFull
import CIV.Statements.SerrinInteriorEstimates

/-!
# Full-fluid regularity from the imported gradient criterion

Scott Armstrong and Vlad Vicol's CIV formalization gives a universal scaled
Dirichlet lower bound at a terminal singular point. Its contrapositive
applies here to the original suitable unforced fluid, with terminal energy
and preterminal continuity retained. No axisymmetry or smooth pressure
gauge is needed by this endpoint. Viscosity is one, as in the imported
suitable-solution predicate.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology
open CKN CKN.Foundation.Parabolic CKN.Foundation.Euclidean

set_option autoImplicit false

namespace Mettapedia.FluidDynamics.NavierStokes.CIVImportedEndpoint

/-- The full fluid's zero force meets the endpoint's force condition. -/
theorem zero_force_c2 : CIV.ForceC2Bounded (fun _ : ParabolicPoint => (0 : Vec3)) := by
  refine ⟨0, ?_⟩
  intro z hz i α hα
  change |CIV.multiPartial (fun _ : ParabolicPoint => (0 : ℝ)) α z| ≤ 0
  rcases CIV.multiPartial_cases_of_order_le_two (fun _ : ParabolicPoint => (0 : ℝ)) α hα with
    h0 | ⟨j, h1⟩ | ⟨j, l, h2⟩
  · rw [h0]
    norm_num
  · rw [h1]
    simp [CKN.spatialPartial]
  · rw [h2]
    simp [CKN.spatialPartial]

/-- The same suitable unforced fluid is bounded near the origin if its actual
scaled weak-gradient integral tends to zero. Terminal energy is separate. -/
theorem original_unforced_bounded_of_gradient_decay
    (u : ParabolicPoint → Vec3) (Du : ParabolicPoint → Fin 3 → Vec3)
    (p : ParabolicPoint → ℝ)
    (hsol : CKN.IsSuitableWeakSolution (vec3Ball 0 1) (Ioo (-1 : ℝ) 0) 3 u Du p
      (fun _ => (0 : Vec3)))
    (henergy : CIV.GlobalEnergyClass u Du p)
    (hcont : ContinuousOn (fun z : Vec3 × ℝ => u z) CIV.unitCylinder)
    (hdecay : Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
      ∫⁻ w in vec3Ball (0 : Vec3) r ×ˢ Ioo (-(r^2)) 0,
        ENNReal.ofReal (spatialGradientSq u Du w)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    CIV.IsBoundedNear u 0 := by
  classical
  obtain ⟨ε, hε, hcriterion⟩ := CIV.le_limsup_gradient_of_mem_singularSlice 3 (by norm_num)
  by_contra hunbounded
  have hzero : (0 : Vec3) ∈ vec3Ball 0 1 := by
    simp [mem_vec3Ball, vec3EuclideanNorm_zero]
  have hlower := hcriterion u Du p (fun _ => (0 : Vec3)) hsol henergy zero_force_c2 hcont
    0 hzero hunbounded
  rw [hdecay.limsup_eq] at hlower
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hε)) hlower

/-- The compatibility repair changes proof fields while preserving the supplied operator. -/
theorem l2ExtensionInput_operator_preserved
    {T : (Vec3 → ℝ) → Vec3 → ℝ} {A₁ A₂ p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hTsub : ∀ f g, Measurable f → Integrable f volume → MemLp f 2 volume →
      Measurable g → MemLp g 2 volume → ∀ᵐ x ∂volume, |T (f + g) x| ≤
        |T f x| + |T g x|)
    (hTmeas : ∀ f, MemLp f 2 volume → Measurable (T f))
    (hweak : ∀ f, Measurable f → Integrable f volume → MemLp f 2 volume →
      ∀ l : ℝ, 0 < l →
        volume {x | l < |T f x|} ≤
          ENNReal.ofReal A₁ * (∫⁻ x, absE f x) / ENNReal.ofReal l)
    (hstrong : ∀ f, Measurable f → MemLp f 2 volume →
      ∫⁻ x, absE (T f) x ^ 2 ≤
        ENNReal.ofReal (A₂ ^ 2) * ∫⁻ x, absE f x ^ 2)
    (hA₁ : 0 ≤ A₁) (hp1 : 1 < p) (hp2 : p < 2)
    (hcongr : ∀ {f g}, MemLp f 2 volume → MemLp g 2 volume →
      f =ᵐ[volume] g → T f =ᵐ[volume] T g)
    (hadd : ∀ {f g}, MemLp f 2 volume → MemLp g 2 volume →
      T (f + g) =ᵐ[volume] T f + T g)
    (hsmul : ∀ (c : ℝ) {f : Vec3 → ℝ}, MemLp f 2 volume →
      T (c • f) =ᵐ[volume] c • T f)
    (hK : (ENNReal.ofReal (rieszSecondInterpolationConstant A₁ A₂ p)) ^
      (1 / p : ℝ) ≠ ∞) :
    (l2ExtensionInput hTsub hTmeas hweak hstrong hA₁ hp1 hp2 hcongr hadd hsmul hK).T = T := by
  rfl

end Mettapedia.FluidDynamics.NavierStokes.CIVImportedEndpoint
