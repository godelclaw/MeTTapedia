import MettapediaNS.CIVCompressionLimit

/-!
# Original-fluid finite-axis meridional-compression depletion

The same original local unforced fluid supplies the smooth representatives,
vanishing scalar subsequence, actual curl and actual incompressibility.
The quantitative rigidity law gives uniform normalized meridional-compression
depletion on every fixed finite radial interval. Neighbourhood agreement
returns that conclusion to the original angular mean. No independent
velocity limit or pointwise derivative convergence is assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualCompression

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVCirculationComparison CIVComponentRescaling CIVPartialDiffusion
open CIVRawCirculationRescaling CIVRawPotentialVorticity CIVAngularEquation CIVAngularSmooth
open CIVActualMeanWeakEquation CIVPrelimitComponentBounds CIVActualScalarLipschitz
open CIVCompressionLimit CIVActualMeridianMomentum
open scoped Topology ContDiff

/-- Neighbourhood matching preserves the actual normalized radial
coefficient, including the derivative used at the axis. -/
theorem normalizedRadial_eventuallyEq {u v : VelocityField} {z : ProfilePoint}
    (ℓ δ c : ℝ)
    (heq : u =ᶠ[𝓝 (ℓ ^ 2 * z.1, physicalSample ℓ δ c z.2)] v) :
    normalizedRadial u ℓ δ c =ᶠ[𝓝 z] normalizedRadial v ℓ δ c := by
  have hm := CIVMeridianProfiles.component_eventuallyEq (p := sample ℓ δ c z) heq 0
  have hq := CIVSmoothAxisDivision.axisQuotient_eventuallyEq hm
  have hs : Continuous (sample ℓ δ c) := by unfold sample; fun_prop
  change (fun p => -(ℓ ^ 2) * CIVSwirlAxisBound.axisQuotient (component u 0) (sample ℓ δ c p))
    =ᶠ[𝓝 z] (fun p => -(ℓ ^ 2) * CIVSwirlAxisBound.axisQuotient (component v 0) (sample ℓ δ c p))
  exact (hq.comp_tendsto hs.continuousAt.tendsto).mono (fun _ h => congrArg (-(ℓ ^ 2) * ·) h)

/-- Four normalized meridional compression terms, with the true radial
coefficient at the axis. The final term retains its axial scale factor. -/
def normalizedMeridionalSize (v : VelocityField) (ℓ δ c T R : ℝ) : ℝ :=
  |directional (spaceDirection 1) (normalizedAxial v ℓ δ c) (T, (R, 0))| +
    |normalizedRadial v ℓ δ c (T, (R, 0))| +
    |directional (spaceDirection 0) (scaled ℓ δ c ℓ (component v 0)) (T, (R, 0))| +
    |δ * directional (spaceDirection 1) (scaled ℓ δ c ℓ (component v 0)) (T, (R, 0))|

/-- The observer is exactly ell squared times the four physical
meridional quantities at the sampled point. Its axis coefficient retains
the actual radial derivative, rather than a pointwise zero convention. -/
theorem normalizedMeridionalSize_eq_scaled {v : VelocityField} {ℓ δ c T R : ℝ}
    (hδ : δ ≠ 0)
    (h0 : DifferentiableAt ℝ (component v 0) (sample ℓ δ c (T, (R, 0))))
    (h2 : DifferentiableAt ℝ (component v 2) (sample ℓ δ c (T, (R, 0)))) :
    normalizedMeridionalSize v ℓ δ c T R = ℓ ^ 2 *
      (|directional (spaceDirection 1) (component v 2) (sample ℓ δ c (T, (R, 0)))| +
        |CIVActualPotentialEquation.radialCoefficient v (sample ℓ δ c (T, (R, 0)))| +
        |directional (spaceDirection 0) (component v 0) (sample ℓ δ c (T, (R, 0)))| +
        |directional (spaceDirection 1) (component v 0) (sample ℓ δ c (T, (R, 0)))|) := by
  unfold normalizedMeridionalSize normalizedAxial
  rw [directional_scaled h2 1, directional_scaled h0 0, directional_scaled h0 1]
  have ha : ℓ * δ * spaceScale ℓ δ 1 = ℓ ^ 2 := by
    simp only [spaceScale, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    field_simp
  have hr : ℓ * spaceScale ℓ δ 0 = ℓ ^ 2 := by simp [spaceScale, pow_two]
  have hz : δ * (ℓ * spaceScale ℓ δ 1) = ℓ ^ 2 := by
    simp only [spaceScale, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    field_simp
  rw [ha, hr, show δ * (ℓ * spaceScale ℓ δ 1 *
      directional (spaceDirection 1) (component v 0) (sample ℓ δ c (T, (R, 0)))) =
      ℓ ^ 2 * directional (spaceDirection 1) (component v 0) (sample ℓ δ c (T, (R, 0))) by
    rw [← mul_assoc, hz]]
  simp only [normalizedRadial, scaled, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ℓ)]
  ring

/-- Original local fluid hypotheses produce a single subsequence on
which its actual normalized meridional compression vanishes uniformly on
every finite radial interval, including the axis and the retained time. -/
theorem original_meridional_depletion_subsequence
    {u : VelocityField} {p : PressureField} {ℓ c : ℕ → ℝ} {r M C h ε : ℝ}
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
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hmargin : M < r)
    (hc : ∀ᶠ n in atTop, |c n| ≤ M) (hC : 0 ≤ C) (T : ℝ) (hT : T < 0) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ L : ℝ, 0 < L → TendstoUniformlyOn
      (fun n R => normalizedMeridionalSize (meanVelocity u)
        (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h)) (c (σ n)) T R)
      (fun _ => 0) atTop (Icc 0 L) := by
  obtain ⟨G, q, a, g, σ, hσ, hG, hmatch, hlim, ham, hgm, haw, hgw,
      hradial, htrace, hcurl, hsob, hslices, hpde, hcomparison, hdecay, hzae, hqzero⟩ :=
    CIVActualComparison.actual_scalar_abs_comparison hu hp heq hdiv hE hε hbound
      hℓ hℓ0 hh hhhalf hmargin hc hC T hT
  let δ : ℕ → ℝ := fun n => (ℓ n) ^ (2 * h)
  let V : ℕ → Profile := fun n => scaled (ℓ n) (δ n) (c n) (ℓ n)
    (component (meanVelocity (G n)) 0)
  let W : ℕ → Profile := fun n => normalizedAxial (meanVelocity (G n)) (ℓ n) (δ n) (c n)
  let B : ℕ → Profile := fun n => normalizedRadial (meanVelocity (G n)) (ℓ n) (δ n) (c n)
  let K := jetConstant C (-T)
  have hb : 0 < -T := neg_pos.mpr hT
  have hK : 0 ≤ K := jetConstant_nonneg hC hb
  have hV : ∀ n, ContDiff ℝ ∞ (V n) := fun n =>
    scaled_smooth (CIVMeridianProfiles.component_smooth (meanVelocity_contDiff (hG n)) 0) _ _ _ _
  have hW : ∀ n, ContDiff ℝ ∞ (W n) := fun n =>
    normalizedAxial_smooth (meanVelocity_contDiff (hG n)) _ _ _
  have hrot (n : ℕ) : ∀ x : SpaceTime, ∀ θ, meanVelocity (G n) (x.1, SwirlBudget.rot θ x.2) =
      SwirlBudget.rot θ (meanVelocity (G n) x) := by
    intro x θ
    exact AveragedSwirl.meanVel_rot ((hG n).continuous.comp
      (continuous_const.prodMk continuous_id)) θ x.2
  have hB : ∀ n, ContDiff ℝ ∞ (B n) := fun n =>
    normalizedRadial_smooth (meanVelocity_contDiff (hG n)) (hrot n) _ _ _
  have hrel (n : ℕ) (R : ℝ) : V n (T, (R, 0)) = -R * B n (T, (R, 0)) :=
    (congrFun (normalizedRadial_velocity (meanVelocity_contDiff (hG n)) (hrot n)
      (ℓ n) (δ n) (c n)) (T, (R, 0))).symm
  have hcomponents := component_bounds_of_actual_mean_germs hu hbound
    hℓ hℓ0 hh hhhalf hmargin hc hmatch
  have hjet : ∀ L η : ℝ, 0 < L → 0 < η → ∀ᶠ n in atTop,
      ∀ R ∈ Icc 0 L, ∀ z ∈ Icc 0 η,
        |V (σ n) (T, (R, z))| ≤ K ∧
        |directional (spaceDirection 0) (W (σ n)) (T, (R, z))| ≤ K ∧
        |directional (spaceDirection 1) (V (σ n)) (T, (R, z))| ≤ K ∧
        |directional (spaceDirection 1) (directional (spaceDirection 1) (W (σ n))) (T, (R, z))| ≤ K := by
    intro L η hL hη
    filter_upwards [hσ.tendsto_atTop.eventually (hcomponents (-T) (L + η + 1) (-T) hb)]
      with n hn R hR z hz
    have hbox : (R, z) ∈ box (L + η + 1) := by
      refine ⟨⟨hR.1, ?_⟩, ?_, ?_⟩ <;> linarith [hR.2, hz.1, hz.2]
    have hn' := hn T (by simp) (R, z) hbox
    have hfirst (i : Fin 3) (j : Fin 2) :
        |directional (spaceDirection j)
          (scaled (ℓ (σ n)) (δ (σ n)) (c (σ n))
            ((ℓ (σ n)) ^ (2 * componentWeight h i)) (component (meanVelocity (G (σ n))) i))
          (T, (R, z))| ≤ K := by
      have he := first_exponent_bounds hh.le hhhalf.le i j
      exact ((hn' i).2.1 j).trans (time_power_le_jetConstant hC hb (by simp) he.1 he.2)
    have hsecond (i : Fin 3) (j k : Fin 2) :
        |directional (spaceDirection j) (directional (spaceDirection k)
          (scaled (ℓ (σ n)) (δ (σ n)) (c (σ n))
            ((ℓ (σ n)) ^ (2 * componentWeight h i)) (component (meanVelocity (G (σ n))) i)))
          (T, (R, z))| ≤ K := by
      have he := second_exponent_bounds hh.le hhhalf.le i j k
      exact ((hn' i).2.2 j k).trans (time_power_le_jetConstant hC hb (by simp) he.1 he.2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hv := (hn' 0).1.trans (time_power_le_jetConstant hC hb (by simp)
        (by norm_num [componentWeight]) (by norm_num [componentWeight]))
      simpa only [V, δ, component_amplitude (hℓ (σ n)) h 0, ite_true] using hv
    · simpa only [W, normalizedAxial, δ, component_amplitude (hℓ (σ n)) h 2,
        show (2 : Fin 3) ≠ 0 by decide, ite_false] using hfirst 2 0
    · simpa only [V, δ, component_amplitude (hℓ (σ n)) h 0, ite_true] using hfirst 0 1
    · simpa only [W, normalizedAxial, δ, component_amplitude (hℓ (σ n)) h 2,
        show (2 : Fin 3) ≠ 0 by decide, ite_false] using hsecond 2 1 1
  have hdn : ∀ L : ℝ, 0 < L → ∀ᶠ n in atTop, ∀ R ∈ Ioo 0 L,
      meridianDivergence (V (σ n)) (W (σ n)) (T, (R, 0)) = 0 := by
    intro L hL
    have hmem := CIVOriginalRescaling.eventually_sample_mem_cylinder
      hℓ hℓ0 hh hhhalf hmargin hc (T := -T) (L := L + 1) hb
    filter_upwards [hσ.tendsto_atTop.eventually hmem,
      hσ.tendsto_atTop.eventually (hmatch (-T) (L + 1) (-T) hb)] with n hn hm R hR
    have hbox : (R, (0 : ℝ)) ∈ box (L + 1) := by
      refine ⟨⟨hR.1.le, ?_⟩, ?_, ?_⟩ <;> linarith [hR.2]
    have hx := hn T (by simp) (R, 0) hbox
    have he := hm T (by simp) (R, 0) hbox
    have hdorig := CIVAngularLocal.mean_incompressible_on_cylinder
      (hu.of_le (by simp)) hx.1 (mem_ball_zero_iff.mp hx.2)
      (fun y hy => hdiv (((ℓ (σ n)) ^ 2 * T), y) ⟨hx.1, hy⟩)
    have hdG := (CIVAngularLocal.divergence_congr_of_eventuallyEq he).symm.trans hdorig
    have hv := meanVelocity_contDiff (hG (σ n))
    have hrot : ∀ x : SpaceTime, ∀ θ, meanVelocity (G (σ n)) (x.1, SwirlBudget.rot θ x.2) =
        SwirlBudget.rot θ (meanVelocity (G (σ n)) x) := by
      intro x θ
      exact AveragedSwirl.meanVel_rot ((hG (σ n)).continuous.comp
        (continuous_const.prodMk continuous_id)) θ x.2
    change meridianDivergence (scaled _ _ _ _ _) (scaled _ _ _ _ _) _ = 0
    rw [CIVRawPotentialRescaling.normalized_meridianDivergence_eq_actual hv hrot
      (hℓ (σ n)).ne' (Real.rpow_pos_of_pos (hℓ (σ n)) (2 * h)).ne' hR.1.ne', hdG, mul_zero]
  have hqn : ∀ ρ L η ε : ℝ, 0 < ρ → 0 < ε → ∀ᶠ n in atTop,
      ∀ R ∈ Icc ρ L, ∀ z ∈ Icc 0 η,
        |scalar (δ (σ n)) (V (σ n)) (W (σ n)) (T, (R, z))| ≤ ε := by
    intro ρ L η ε hρ hε
    simpa only [zero_add, normalizedPotential, V, W, normalizedAxial, δ] using
      (eventually_scalar_rectangle_bound (σ := σ)
        (Q := fun n => normalizedPotential (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n))
        hlim hqzero (ρ := ρ) (L := L) (Z := 0)
        (η := η) hρ hε)
  have hδ := (CIVOriginalRescaling.anisotropic_scales_tendsto_zero hℓ hℓ0 hh hhhalf).1
  have hsource := compression_tendsto_uniformly_zero
    (fun n => hV (σ n)) (fun n => hW (σ n)) (hδ.comp hσ.tendsto_atTop) hK hjet hdn hqn
  have hδK : Tendsto (fun n => |δ (σ n)| * K) atTop (𝓝 0) := by
    simpa only [Function.comp_def, δ, zero_mul, abs_zero] using
      (hδ.comp hσ.tendsto_atTop).abs.mul_const K
  have hsourcefull : ∀ L : ℝ, 0 < L → TendstoUniformlyOn
      (fun n R => normalizedMeridionalSize (meanVelocity (G (σ n)))
        (ℓ (σ n)) (δ (σ n)) (c (σ n)) T R) (fun _ => 0) atTop (Icc 0 L) := by
    intro L hL
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have he : 0 < ε / 8 := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hsource L hL) (ε / 8) he,
      hdn L hL, hjet L 1 hL zero_lt_one,
      hδK.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))]
      with n hn hdn' hjn hδn R hR
    have haxial (r : ℝ) (hr : r ∈ Icc 0 L) :
        |directional (spaceDirection 1) (W (σ n)) (T, (r, 0))| ≤ ε / 8 := by
      simpa only [Real.dist_eq, zero_sub, abs_neg] using (hn r hr).le
    have hrparts := CIVFiniteRadiusRigidity.radial_compression_bound
      (hV (σ n)) (hB (σ n)) hL he.le
      (fun r _ => hrel (σ n) r) hdn' haxial R hR
    have hVz := (hjn R hR 0 ⟨le_rfl, zero_le_one⟩).2.2.1
    have hlast : |δ (σ n) * directional (spaceDirection 1) (V (σ n)) (T, (R, 0))| < ε / 4 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hVz (abs_nonneg _)).trans_lt hδn
    have hsum : normalizedMeridionalSize (meanVelocity (G (σ n)))
        (ℓ (σ n)) (δ (σ n)) (c (σ n)) T R < ε := by
      change |directional (spaceDirection 1) (W (σ n)) (T, (R, 0))| +
        |B (σ n) (T, (R, 0))| + |directional (spaceDirection 0) (V (σ n)) (T, (R, 0))| +
        |δ (σ n) * directional (spaceDirection 1) (V (σ n)) (T, (R, 0))| < ε
      linarith [haxial R hR, hrparts.1, hrparts.2]
    have hnonneg : 0 ≤ normalizedMeridionalSize (meanVelocity (G (σ n)))
        (ℓ (σ n)) (δ (σ n)) (c (σ n)) T R := by unfold normalizedMeridionalSize; positivity
    simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnonneg] using hsum
  refine ⟨σ, hσ, ?_⟩
  intro L hL
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hsourcefull L hL) ε hε,
    hσ.tendsto_atTop.eventually (hmatch (-T) (L + 1) (-T) hb)] with n hn hm R hR
  have hbox : (R, (0 : ℝ)) ∈ box (L + 1) := by
    refine ⟨⟨hR.1, ?_⟩, ?_, ?_⟩ <;> linarith [hR.2]
  have hm' := hm T (by simp) (R, 0) hbox
  have heW := scaled_component_eventuallyEq (p := (T, (R, 0)))
    (ℓ (σ n)) (δ (σ n)) (c (σ n)) (ℓ (σ n) * δ (σ n)) 2 hm'
  have heV := scaled_component_eventuallyEq (p := (T, (R, 0)))
    (ℓ (σ n)) (δ (σ n)) (c (σ n)) (ℓ (σ n)) 0 hm'
  have heB := normalizedRadial_eventuallyEq (z := (T, (R, 0)))
    (ℓ (σ n)) (δ (σ n)) (c (σ n)) hm'
  have hid : normalizedMeridionalSize (meanVelocity u)
      (ℓ (σ n)) (δ (σ n)) (c (σ n)) T R =
    normalizedMeridionalSize (meanVelocity (G (σ n)))
      (ℓ (σ n)) (δ (σ n)) (c (σ n)) T R := by
    unfold normalizedMeridionalSize normalizedAxial
    rw [(directional_eventuallyEq heW 1).eq_of_nhds, heB.eq_of_nhds,
      (directional_eventuallyEq heV 0).eq_of_nhds, (directional_eventuallyEq heV 1).eq_of_nhds]
  change dist 0 (normalizedMeridionalSize (meanVelocity u)
    (ℓ (σ n)) (δ (σ n)) (c (σ n)) T R) < ε
  rw [hid]
  exact hn R hR

end Mettapedia.FluidDynamics.NavierStokes.CIVActualCompression
