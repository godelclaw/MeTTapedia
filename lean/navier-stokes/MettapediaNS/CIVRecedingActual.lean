import MettapediaNS.CIVRecedingWeakEquation
import MettapediaNS.CIVRecedingGeometry
import MettapediaNS.CIVPrelimitComponentBounds
import MettapediaNS.CIVActualScalarLipschitz

/-!
# One actual original-fluid source in the receding-axis geometry

The moving physical cover, original germs, pressure, incompressibility,
internally generated force, full component C2 and tested scalar equation
come from one chosen family. Its centers are constant in rescaled time.
No equation outside the original agreement domains is asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingActual

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRawPotentialVorticity
open CIVAngularEquation CIVAngularSmooth CIVRawScalarSources CIVRawCurlForce
open CIVRecedingEquation CIVRecedingWeakEquation CIVRecedingGeometry
open CIVPrelimitExtensions CIVPrelimitPressure CIVPrelimitComponentBounds CIVActualScalarLipschitz
open scoped Topology ContDiff

def actualScalar (g : VelocityField) (ℓ δ a c : ℝ) : Profile :=
  translate a (radiusProduct (normalizedPotential (meanVelocity g) ℓ δ c))

def actualRadialFlux (g : VelocityField) (ℓ δ a c : ℝ) : Profile :=
  translate a (radialFlux (scaled ℓ δ c ℓ (component (meanVelocity g) 0))
    (normalizedPotential (meanVelocity g) ℓ δ c) (axialForce (internalForce g) ℓ δ c))

def actualAxialFlux (g : VelocityField) (ℓ δ a c : ℝ) : Profile :=
  translate a (axialFlux δ (scaled ℓ δ c (ℓ * δ) (component (meanVelocity g) 2))
    (swirlCoefficient (meanVelocity g) ℓ δ c) (radialForce (internalForce g) ℓ δ c)
    (normalizedPotential (meanVelocity g) ℓ δ c))

/-- This concrete source data contains only observations of the
original fluid and its same smooth representative. -/
structure SampleData (u g : VelocityField) (ℓ δ a c r C h b ε t : ℝ) (x : Plane) : Prop where
  original_domain : (ℓ ^ 2 * t, movingSample ℓ δ a c x) ∈
    CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r
  positive_radius : 0 < x.1 + a
  velocity_germ : u =ᶠ[𝓝 (ℓ ^ 2 * t, movingSample ℓ δ a c x)] g
  mean_germ : meanVelocity u =ᶠ[𝓝 (ℓ ^ 2 * t, movingSample ℓ δ a c x)] meanVelocity g
  force_germ : internalForce u =ᶠ[𝓝 (ℓ ^ 2 * t, movingSample ℓ δ a c x)] internalForce g
  divergence : spatialDivergence (meanVelocity g) (ℓ ^ 2 * t) (movingSample ℓ δ a c x) = 0
  momentum_germ : (fun z : SpaceTime => navierStokesResidual (meanVelocity g)
    (meanPressure (CIVPressureGauge.canonicalPressure g)) z.1 z.2)
      =ᶠ[𝓝 (ℓ ^ 2 * t, movingSample ℓ δ a c x)] internalForce g
  force_price : ℓ ^ 3 * ‖internalForce g (ℓ ^ 2 * t, movingSample ℓ δ a c x)‖ ≤
    ε ^ 2 / (b * Real.sqrt b)
  jets : ∀ i : Fin 3,
    let f := translate a (scaled ℓ δ c (ℓ ^ (2 * componentWeight h i)) (component (meanVelocity g) i))
    |f (t, x)| ≤ C * (-t) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) f (t, x)| ≤
        C * (-t) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j) (directional (spaceDirection k) f) (t, x)| ≤
        C * (-t) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2)))
  common_jet : ∀ i : Fin 3,
    let f := translate a (scaled ℓ δ c (ℓ ^ (2 * componentWeight h i)) (component (meanVelocity g) i))
    |f (t, x)| ≤ jetConstant C b ∧
      (∀ j : Fin 2, |directional (spaceDirection j) f (t, x)| ≤ jetConstant C b) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j) (directional (spaceDirection k) f) (t, x)| ≤
        jetConstant C b)

private theorem raw_fields_smooth {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) :
    ContDiff ℝ ∞ (radiusProduct (normalizedPotential (meanVelocity g) ℓ δ c)) ∧
      ContDiff ℝ ∞ (radialFlux (scaled ℓ δ c ℓ (component (meanVelocity g) 0))
        (normalizedPotential (meanVelocity g) ℓ δ c) (axialForce (internalForce g) ℓ δ c)) ∧
      ContDiff ℝ ∞ (axialFlux δ (scaled ℓ δ c (ℓ * δ) (component (meanVelocity g) 2))
        (swirlCoefficient (meanVelocity g) ℓ δ c) (radialForce (internalForce g) ℓ δ c)
        (normalizedPotential (meanVelocity g) ℓ δ c)) := by
  have hv := meanVelocity_contDiff hg
  have hrot : ∀ x : SpaceTime, ∀ θ, meanVelocity g (x.1, SwirlBudget.rot θ x.2) =
      SwirlBudget.rot θ (meanVelocity g x) := by
    intro x θ
    exact AveragedSwirl.meanVel_rot (hg.continuous.comp (continuous_const.prodMk continuous_id)) θ x.2
  have hF := CIVActualCurlForceLimit.internalForce_smooth hg
  have hFr := CIVActualCurlForceLimit.internalForce_equivariant hg
  have hQ := normalizedPotential_smooth hv hrot ℓ δ c
  exact ⟨radiusProduct_smooth hQ,
    radialFlux_smooth (U := axialForce (internalForce g) ℓ δ c)
      (CIVRawCirculationRescaling.scaled_smooth (CIVMeridianProfiles.component_smooth hv 0) _ _ _ _) hQ
      (CIVRawCirculationRescaling.scaled_smooth (CIVMeridianProfiles.component_smooth hF 2) _ _ _ _),
    axialFlux_smooth (A := swirlCoefficient (meanVelocity g) ℓ δ c)
      (B := radialForce (internalForce g) ℓ δ c) (Q := normalizedPotential (meanVelocity g) ℓ δ c) δ
      (CIVRawCirculationRescaling.scaled_smooth (CIVMeridianProfiles.component_smooth hv 2) _ _ _ _)
      (swirlCoefficient_smooth hv hrot hℓ)
      (CIVRawCirculationRescaling.scaled_smooth
        (CIVActualPotentialEquation.radialCoefficient_smooth hF hFr) _ _ _ _) hQ⟩

/-- Qualitative smoothness of each actual representative is distinct
from uniform bounds on its time or force derivatives. -/
theorem actual_fields_smooth {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ δ a c : ℝ} (hℓ : ℓ ≠ 0) :
    ContDiff ℝ ∞ (actualScalar g ℓ δ a c) ∧
      ContDiff ℝ ∞ (actualRadialFlux g ℓ δ a c) ∧ ContDiff ℝ ∞ (actualAxialFlux g ℓ δ a c) := by
  obtain ⟨hΘ, hR, hZ⟩ := raw_fields_smooth (δ := δ) (c := c) hg hℓ
  exact ⟨translate_smooth hΘ a, translate_smooth hR a, translate_smooth hZ a⟩

/-- The pointwise density equation is derived from the same source
germs as its weak equation, on the actual positive-radius domain. -/
theorem densityResidual_of_source {u g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ δ a c r C h b ε t : ℝ} {x : Plane} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0)
    (D : SampleData u g ℓ δ a c r C h b ε t x) :
    densityResidual δ (actualScalar g ℓ δ a c) (actualRadialFlux g ℓ δ a c)
      (actualAxialFlux g ℓ δ a c) (t, x) = 0 := by
  obtain ⟨hΘ, hR, hZ⟩ := raw_fields_smooth (δ := δ) (c := c) hg hℓ
  unfold actualScalar actualRadialFlux actualAxialFlux
  rw [densityResidual_translate hΘ hR hZ]
  have hshift : (t, x) + (0, (a, 0)) = (t, (x.1 + a, x.2)) := by ext <;> simp
  unfold translate
  rw [hshift]
  apply actual_mean_density_equation (p := (t, (x.1 + a, x.2))) (c := c)
    hg hℓ hδ D.positive_radius.ne' D.divergence
  have hs : Tendsto (fun y : Space => (ℓ ^ 2 * t, y))
      (𝓝 (movingSample ℓ δ a c x)) (𝓝 (ℓ ^ 2 * t, movingSample ℓ δ a c x)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  simpa only [Function.comp_def, movingSample] using D.momentum_germ.comp_tendsto hs

/-- The complete receding source is produced from original local NS.
Every prefix is chosen after its fixed cylinder and before its tests;
the same internally generated force pays all of them. -/
theorem exists_actual_receding_source
    {u : VelocityField} {p : PressureField} {ℓ a c : ℕ → ℝ} {r M C h ε : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hp : ∀ s ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (s, y)) (ball (0 : Space) r))
    (heq : ∀ s ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r,
      navierStokesResidual u p s y = 0)
    (hdiv : ∀ z ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r, spatialDivergence u z.1 z.2 = 0)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r), weightedDefect u z ≤ ε)
    (hε : 0 ≤ ε)
    (hbound : ∀ z : ProfilePoint,
      (z.1, pack z.2.1 0 z.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ z.2.1 → ∀ i : Fin 3,
      |component (meanVelocity u) i z| ≤ C * (-z.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) (component (meanVelocity u) i) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j)
        (directional (spaceDirection k) (component (meanVelocity u) i)) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (ha : Tendsto a atTop atTop) (hh : 0 < h) (hhhalf : h < 1 / 2)
    (hmargin : M < r)
    (hcenter : ∀ᶠ n in atTop, ‖pack (ℓ n * a n) 0 (c n)‖ ≤ M) (hC : 0 ≤ C) :
    ∃ G : ℕ → VelocityField, (∀ n, ContDiff ℝ ∞ (G n)) ∧
      ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop,
        (∀ t ∈ Icc (-T) (-b), ∀ x ∈ window L,
          SampleData u (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) r C h b ε t x) ∧
        (∀ φ : Profile, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Icc (-T) (-b) ×ˢ window L →
          (∫ z, weakDensityIntegrand ((ℓ n) ^ (2 * h))
            (actualScalar (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n))
            (actualRadialFlux (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n))
            (actualAxialFlux (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n)) φ z) = 0) := by
  let δ : ℕ → ℝ := fun n => (ℓ n) ^ (2 * h)
  have hc : ∀ᶠ n in atTop, |c n| ≤ M := hcenter.mono (fun _ hn => axial_center_le hn)
  have hscales := CIVOriginalRescaling.anisotropic_scales_tendsto_zero hℓ hℓ0 hh hhhalf
  obtain ⟨G, Ω, hdata, _hfixedcover⟩ := exists_exhausting_extensions hu hℓ hℓ0 hscales.2 hmargin hc
  have hcover := moving_cover_of_retained_domains hℓ hℓ0 hscales.2 hmargin hcenter
    (fun n => (hdata n).2.2.2.2.2)
  refine ⟨G, fun n => (hdata n).1, ?_⟩
  intro T L b hb
  filter_upwards [hcover T L b hb, eventually_positive_translated_radius ha L]
    with n hcn hpos
  have hshift (z : ProfilePoint) : z + (0, (a n, 0)) = (z.1, (z.2.1 + a n, z.2.2)) := by
    ext <;> simp
  have hpoint : ∀ t ∈ Icc (-T) (-b), ∀ x ∈ window L,
      SampleData u (G n) (ℓ n) (δ n) (a n) (c n) r C h b ε t x := by
    intro t ht x hx
    let q : SpaceTime := ((ℓ n) ^ 2 * t, movingSample (ℓ n) (δ n) (a n) (c n) x)
    let y : ProfilePoint := (t, (x.1 + a n, x.2))
    have hin := hcn t ht x hx
    have hq : q ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r := (hdata n).2.2.1 hin.2
    have hgm := mean_force_germs_of_extension (hdata n).2.1 (hdata n).2.2.2.1
      (hdata n).2.2.2.2.1 hin.2
    have hgood : (ℓ n) ^ 4 < r ^ 2 / 2 := by linarith [hin.1.1.1, hin.1.1.2]
    have hpg := pressure_germs_on_inner_cylinder hp heq (hdata n).1 (hdata n).2.1
      (hdata n).2.2.1 (hdata n).2.2.2.2.1 ((hdata n).2.2.2.2.2 hgood)
      (hℓ n) hmargin hin.1
    have hdorig := CIVAngularLocal.mean_incompressible_on_cylinder
      (hu.of_le (by simp)) hq.1 (mem_ball_zero_iff.mp hq.2)
      (fun z hz => hdiv (q.1, z) ⟨hq.1, hz⟩)
    have hdG := (CIVAngularLocal.divergence_congr_of_eventuallyEq hgm.2.1).symm.trans hdorig
    have hprice := CIVOriginalRescaling.scaled_mean_residual_le (hu.of_le (by simp))
      (hp _ hq.1) (hℓ n) hb ht.2 hq hε (fun z hz => heq _ hq.1 z hz) hE
    have hF0 := mean_residual_eventuallyEq_internalForce (hu.of_le (by simp)) hp heq hq
    change (ℓ n) ^ 3 * ‖navierStokesResidual (meanVelocity u) (meanPressure p) q.1 q.2‖ ≤ _ at hprice
    rw [hF0.eq_of_nhds, hgm.2.2.eq_of_nhds] at hprice
    have hjets : ∀ i : Fin 3,
        let f := translate (a n) (scaled (ℓ n) (δ n) (c n)
          ((ℓ n) ^ (2 * componentWeight h i)) (component (meanVelocity (G n)) i))
        |f (t, x)| ≤ C * (-t) ^ (-componentWeight h i) ∧
          (∀ j : Fin 2, |directional (spaceDirection j) f (t, x)| ≤
            C * (-t) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
          (∀ j k : Fin 2, |directional (spaceDirection j) (directional (spaceDirection k) f) (t, x)| ≤
            C * (-t) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))) := by
      intro i
      have hsrc := hbound (sample (ℓ n) (δ n) (c n) y) hq
        (mul_nonneg (hℓ n).le (hpos x hx).le) i
      have hd := component_contDiffAt (p := sample (ℓ n) (δ n) (c n) y)
        ((meanVelocity_contDiffOn_cylinder hu).of_le (by simp)) hq i
      have hs : 0 < -t := by linarith [ht.2]
      have he : -((ℓ n) ^ 2 * t) = (ℓ n) ^ 2 * (-t) := by ring
      simp only [show (sample (ℓ n) (δ n) (c n) y).1 = (ℓ n) ^ 2 * t from rfl, he] at hsrc
      have hgerm := scaled_component_eventuallyEq (p := y) (ℓ n) (δ n) (c n)
        ((ℓ n) ^ (2 * componentWeight h i)) i hgm.2.1
      have hgs := CIVRawCirculationRescaling.scaled_smooth
        (CIVMeridianProfiles.component_smooth (meanVelocity_contDiff (hdata n).1) i)
        (ℓ n) (δ n) (c n) ((ℓ n) ^ (2 * componentWeight h i))
      refine ⟨?_, ?_, ?_⟩
      · have hval := normalized_bound (γ := componentWeight h i) (hℓ n) hs hsrc.1
        have hvalG : |scaled (ℓ n) (δ n) (c n) ((ℓ n) ^ (2 * componentWeight h i))
            (component (meanVelocity (G n)) i) y| ≤ C * (-t) ^ (-componentWeight h i) := by
          rw [← hgerm.eq_of_nhds]
          exact hval
        simpa only [translate, hshift, y] using hvalG
      · intro j
        rw [directional_translate hgs]
        have hv := first_derivative_bound (h := h) (c := c n) (p := y) (α := componentWeight h i)
          (hℓ n) hs (hd.differentiableAt (by norm_num)) j (hsrc.2.1 j)
        rw [(directional_eventuallyEq hgerm j).eq_of_nhds] at hv
        simpa only [translate, hshift, y] using hv
      · intro j k
        rw [directional_translate hgs, directional_translate (directional_smooth hgs _)]
        have hv := second_derivative_bound (h := h) (c := c n) (p := y) (α := componentWeight h i)
          (hℓ n) hs hd j k (hsrc.2.2 j k)
        rw [(directional_eventuallyEq (directional_eventuallyEq hgerm k) j).eq_of_nhds] at hv
        simpa only [translate, hshift, y] using hv
    refine {
      original_domain := hq
      positive_radius := hpos x hx
      velocity_germ := hgm.1
      mean_germ := hgm.2.1
      force_germ := hgm.2.2
      divergence := hdG
      momentum_germ := hpg.2.2.2
      force_price := hprice
      jets := hjets
      common_jet := ?_ }
    intro i
    have hvexp : 0 ≤ componentWeight h i ∧ componentWeight h i ≤ 2 := by
      unfold componentWeight
      split_ifs <;> constructor <;> linarith
    refine ⟨(hjets i).1.trans (time_power_le_jetConstant hC hb ht.2 hvexp.1 hvexp.2), ?_, ?_⟩
    · intro j
      have hj := first_exponent_bounds hh.le hhhalf.le i j
      exact ((hjets i).2.1 j).trans (time_power_le_jetConstant hC hb ht.2 hj.1 hj.2)
    · intro j k
      have hj := second_exponent_bounds hh.le hhhalf.le i j k
      exact ((hjets i).2.2 j k).trans (time_power_le_jetConstant hC hb ht.2 hj.1 hj.2)
  refine ⟨hpoint, ?_⟩
  intro φ hφ hc hs
  apply actual_translated_weak_equation (hdata n).1 (hℓ n).ne'
    (Real.rpow_pos_of_pos (hℓ n) (2 * h)).ne' (a n) hφ hc
  · intro z hz
    simpa only [Prod.fst_add, Prod.snd_add, add_zero] using
      (hpoint z.1 (hs hz).1 z.2 (hs hz).2).positive_radius.ne'
  · intro z hz
    simpa only [hshift, movingSample, δ] using
      (hpoint z.1 (hs hz).1 z.2 (hs hz).2).divergence
  · intro z hz
    have hm := (hpoint z.1 (hs hz).1 z.2 (hs hz).2).momentum_germ
    have hslice : Tendsto (fun y : Space => ((ℓ n) ^ 2 * z.1, y))
        (𝓝 (movingSample (ℓ n) (δ n) (a n) (c n) z.2))
        (𝓝 ((ℓ n) ^ 2 * z.1, movingSample (ℓ n) (δ n) (a n) (c n) z.2)) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    simpa only [hshift, movingSample, δ, Function.comp_def] using
      hm.comp_tendsto hslice

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingActual
