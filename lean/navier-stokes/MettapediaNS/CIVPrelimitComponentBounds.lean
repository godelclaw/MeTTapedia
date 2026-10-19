import MettapediaNS.CIVPrelimitExtensions

/-!
# Full CIV component bounds for the same actual prelimit family

The family here is supplied by the actual original-fluid extension
consumer. Its mean agrees with the original mean on a neighbourhood.
Affine sampling preserves that agreement and both orders of genuine
spatial differentiation. The full original anisotropic C2 bounds,
including swirl, therefore hold for this SAME family with unchanged
constants. A second independently chosen family is not used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitComponentBounds

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVComponentRescaling CIVMeridianProfiles CIVPartialDiffusion CIVAngularEquation
open CIVAngularSmooth CIVCirculation CIVCirculationComparison
open scoped Topology ContDiff

/-- The actual affine observation preserves the physical germ before
any derivatives or estimates are taken. -/
theorem scaled_component_eventuallyEq {u v : VelocityField} {p : ProfilePoint}
    (ℓ δ c a : ℝ) (i : Fin 3)
    (heq : u =ᶠ[𝓝 (ℓ ^ 2 * p.1, physicalSample ℓ δ c p.2)] v) :
    scaled ℓ δ c a (component u i) =ᶠ[𝓝 p] scaled ℓ δ c a (component v i) := by
  have hm : component u i =ᶠ[𝓝 (sample ℓ δ c p)] component v i :=
    component_eventuallyEq (p := sample ℓ δ c p) heq i
  have hc : Continuous (sample ℓ δ c) := by unfold sample; fun_prop
  exact (hm.comp_tendsto hc.continuousAt.tendsto).mono (fun _ h => congrArg (a * ·) h)

theorem directional_eventuallyEq {f g : Profile} {p : ProfilePoint}
    (heq : f =ᶠ[𝓝 p] g) (j : Fin 2) :
    directional (spaceDirection j) f =ᶠ[𝓝 p] directional (spaceDirection j) g :=
  (heq.fderiv (𝕜 := ℝ)).mono (fun _ h => congrArg (fun L => L (spaceDirection j)) h)

/-- Local mean matching comes from the actual original-fluid family.
Every original component and derivative bound transfers to that family,
with the same fixed-cylinder order of quantifiers and the same C. -/
theorem component_bounds_of_actual_mean_germs {u : VelocityField} {G : ℕ → VelocityField}
    {ℓ c : ℕ → ℝ} {h r M C : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hbound : ∀ p : ProfilePoint,
      (p.1, pack p.2.1 0 p.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ p.2.1 → ∀ i : Fin 3,
      |component (meanVelocity u) i p| ≤ C * (-p.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) (component (meanVelocity u) i) p| ≤
        C * (-p.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j)
        (directional (spaceDirection k) (component (meanVelocity u) i)) p| ≤
        C * (-p.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hmargin : M < r)
    (hc : ∀ᶠ n in atTop, |c n| ≤ M)
    (hmatch : ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
      meanVelocity u =ᶠ[𝓝 ((ℓ n) ^ 2 * t,
        physicalSample (ℓ n) ((ℓ n) ^ (2 * h)) (c n) x)] meanVelocity (G n)) :
    ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L, ∀ i : Fin 3,
      let f := scaled (ℓ n) ((ℓ n) ^ (2 * h)) (c n)
        ((ℓ n) ^ (2 * componentWeight h i)) (component (meanVelocity (G n)) i)
      |f (t, x)| ≤ C * (-t) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) f (t, x)| ≤
        C * (-t) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j) (directional (spaceDirection k) f) (t, x)| ≤
        C * (-t) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))) := by
  intro T L b hb
  have hbnd := CIVComponentRescaling.eventually_component_bounds
    ((meanVelocity_contDiffOn_cylinder hu).of_le (by simp)) hbound hℓ hℓ0 hh hhhalf hmargin hc
    (T := T) (L := L) hb
  filter_upwards [hmatch T L b hb, hbnd] with n hn hbn t ht x hx i
  have he := scaled_component_eventuallyEq (p := (t, x)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)
    ((ℓ n) ^ (2 * componentWeight h i)) i (hn t ht x hx)
  have hbi := hbn t ht x hx i
  refine ⟨?_, ?_, ?_⟩
  · rw [← he.eq_of_nhds]
    exact hbi.1
  · intro j
    rw [← (directional_eventuallyEq he j).eq_of_nhds]
    exact hbi.2.1 j
  · intro j k
    rw [← (directional_eventuallyEq (directional_eventuallyEq he k) j).eq_of_nhds]
    exact hbi.2.2 j k

end Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitComponentBounds
