import MettapediaNS.CIVEnstrophyGradient
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Terminal time integrals of the original cutoff gradient

The time integral is genuinely integrable up to the open terminal time.
The same finite growth allowance gives decay after the parabolic
normalization. The observation here retains its fixed spatial cutoff;
the weak-gradient, inner-ball and local regularity interfaces are separate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVScaledGradientTime

open Set Filter Function MeasureTheory Metric InnerProductSpace
open _root_.NavierStokes.ProblemStatement
  (VelocityField PressureField navierStokesResidual spatialDivergence)
open _root_.NavierStokes.AxisymmetricFields (ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open SwirlBudget CIVAngularEquation CIVAngularTensor CIVEnstrophyGradient CIVWeightedAngularTensor
open CIVAnnularPerturbation CIVWeightedPerturbation CIVComponentRescaling
open CIVRecedingPhysicalObservers CIVCirculation CIVPartialDiffusion
open EulerSmoothLimit
open scoped Topology ContDiff

private theorem negative_power_integrable {a β : ℝ} (ha : a < 0) (hβ : β < 1) :
    IntegrableOn (fun t : ℝ => (-t) ^ (-β)) (Ioo a 0) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (-β)) volume 0 (-a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hn := (IntervalIntegrable.iff_comp_neg (by finiteness)).mp hi
  have hn' : IntervalIntegrable (fun t : ℝ => (-t) ^ (-β)) volume a 0 := by
    simpa only [neg_zero, neg_neg] using hn.symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp hn'

private theorem negative_power_integral {a β : ℝ} (ha : a < 0) (hβ : β < 1) :
    (∫ t in Ioo a 0, (-t) ^ (-β)) = (-a) ^ (1 - β) / (1 - β) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_comp_neg (f := fun t : ℝ => t ^ (-β))]
  rw [integral_rpow (Or.inl (by linarith : -1 < -β))]
  have he : -β + 1 = 1 - β := by ring
  simp only [neg_zero, he, Real.zero_rpow (show 1 - β ≠ 0 by linarith), sub_zero]

private theorem dominated_time_integrable {G : ℝ → ℝ} {a B β : ℝ}
    (ha : a < 0) (hβ : β < 1)
    (hG : ContinuousOn G (Ioo a 0))
    (hG0 : ∀ t ∈ Ioo a 0, 0 ≤ G t)
    (hbound : ∀ t ∈ Ioo a 0, G t ≤ B * (-t) ^ (-β)) :
    IntegrableOn G (Ioo a 0) := by
  apply ((negative_power_integrable ha hβ).const_mul B).mono'
    (hG.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hG0 t ht)]
  exact hbound t ht

/-- A sub-half terminal power gives a vanishing parabolically normalized
time integral, with one fixed allowance. Integrability is derived from
the actual continuity and the bound, including at the open terminal end. -/
theorem scaled_time_integral_tendsto_zero {G : ℝ → ℝ} {a B β : ℝ}
    (ha : a < 0) (hβ : β < 1 / 2)
    (hG : ContinuousOn G (Ico a 0))
    (hG0 : ∀ t ∈ Ico a 0, 0 ≤ G t)
    (hbound : ∀ t ∈ Ico a 0, G t ≤ B * (-t) ^ (-β)) :
    IntegrableOn G (Ioo a 0) ∧
    Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ t in Ioo (-(ℓ ^ 2)) 0, G t) (𝓝[>] 0) (𝓝 0) := by
  have hβ1 : β < 1 := by linarith
  have hi := dominated_time_integrable ha hβ1 (hG.mono Ioo_subset_Ico_self)
    (fun t ht => hG0 t (Ioo_subset_Ico_self ht))
    (fun t ht => hbound t (Ioo_subset_Ico_self ht))
  refine ⟨hi, ?_⟩
  have hsmall : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, a < -(ℓ ^ 2) := by
    have hh : Tendsto (fun ℓ : ℝ => -(ℓ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun ℓ : ℝ => -(ℓ ^ 2)) 0 := (continuousAt_id.pow 2).neg
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact hh.eventually (eventually_gt_nhds ha)
  have hineq : ∀ᶠ ℓ : ℝ in 𝓝[>] 0,
      0 ≤ ℓ⁻¹ * (∫ t in Ioo (-(ℓ ^ 2)) 0, G t) ∧
      ℓ⁻¹ * (∫ t in Ioo (-(ℓ ^ 2)) 0, G t) ≤
        (B / (1 - β)) * ℓ ^ (1 - 2 * β) := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with ℓ hℓ hasmall
    have hℓ0 : 0 < ℓ := hℓ
    have hs : -(ℓ ^ 2) < 0 := neg_neg_of_pos (sq_pos_of_pos hℓ0)
    have hsub : Ioo (-(ℓ ^ 2)) 0 ⊆ Ioo a 0 := fun _ ht => ⟨hasmall.trans ht.1, ht.2⟩
    have hiG := hi.mono_set hsub
    have hiP := (negative_power_integrable hs hβ1).const_mul B
    have hnonneg : 0 ≤ ∫ t in Ioo (-(ℓ ^ 2)) 0, G t := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hG0 t (Ioo_subset_Ico_self (hsub ht))
    refine ⟨mul_nonneg (inv_nonneg.mpr hℓ0.le) hnonneg, ?_⟩
    have hb := setIntegral_mono_on hiG hiP measurableSet_Ioo
      (fun t ht => hbound t (Ioo_subset_Ico_self (hsub ht)))
    rw [integral_const_mul, negative_power_integral hs hβ1, neg_neg] at hb
    have he : (ℓ ^ 2) ^ (1 - β) = ℓ ^ (2 * (1 - β)) := by
      rw [Real.rpow_mul hℓ0.le]
      norm_num
    have hscale : ℓ⁻¹ * (B * ((ℓ ^ 2) ^ (1 - β) / (1 - β))) =
        (B / (1 - β)) * ℓ ^ (1 - 2 * β) := by
      rw [he]
      have hpw : ℓ⁻¹ * ℓ ^ (2 * (1 - β)) = ℓ ^ (1 - 2 * β) := by
        rw [← Real.rpow_neg_one ℓ, ← Real.rpow_add hℓ0]
        congr 1
        ring
      calc
        _ = (B / (1 - β)) * (ℓ⁻¹ * ℓ ^ (2 * (1 - β))) := by ring
        _ = _ := by rw [hpw]
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hℓ0.le)).trans_eq hscale
  have hp : 0 < 1 - 2 * β := by linarith
  have hlim : Tendsto (fun ℓ : ℝ => (B / (1 - β)) * ℓ ^ (1 - 2 * β)) (𝓝[>] 0) (𝓝 0) := by
    have hh := (Real.continuousAt_rpow_const (0 : ℝ) (1 - 2 * β) (Or.inr hp.le)).tendsto
    have hh' : Tendsto (fun ℓ : ℝ => ℓ ^ (1 - 2 * β)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hp.ne'] using hh.mono_left nhdsWithin_le_nhds
    simpa using hh'.const_mul (B / (1 - β))
  exact squeeze_zero' (hineq.mono fun _ h => h.1) (hineq.mono fun _ h => h.2) hlim

/-- The full CIV mean geometry and exact original angular defect give
decay of the actual cutoff-gradient time integral. The full fluid is
unforced; its rough internally generated mean force is not discarded.
The regular annulus remains an explicit separate endpoint obligation. -/
theorem original_CIV_cutoff_time_decay {u : VelocityField} {p : PressureField}
    {r ρ R C h ε K a₁ η : ℝ}
    (hR : 0 < R) (hRr : R < r) (hρR : ρ ≤ R)
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hK : 0 ≤ K) (ha₁ : a₁ < 0) (hη : 0 < η) (hηquarter : η ≤ 1 / 4)
    (hsmall : 2 * principalConstant (1 / 8) * (η + ε + ε ^ 2 + 32 * ε ^ 4) < 1 / 2)
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hp : ∀ t ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (heq : ∀ t ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0)
    (hdiv : ∀ t ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r, spatialDivergence u t y = 0)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r), weightedDefect u z ≤ ε)
    (hbound : ∀ z : ProfilePoint,
      (z.1, pack z.2.1 0 z.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ z.2.1 → ∀ i : Fin 3,
      |component (meanVelocity u) i z| ≤ C * (-z.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) (component (meanVelocity u) i) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j)
        (directional (spaceDirection k) (component (meanVelocity u) i)) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hsource : ∀ t ∈ Ico a₁ 0, ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
      ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχrot : ∀ θ y, χ (rot θ y) = χ y)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hsgrad : tsupport (gradient χ) ⊆ closedBall (0 : Space) R \ ball (0 : Space) ρ) :
    ∃ a ∈ Ioo (-(r ^ 2)) 0,
      IntegrableOn (fun t => gradientEnergy χ (fun y => u (t, y))) (Ioo a 0) ∧
      Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ t in Ioo (-(ℓ ^ 2)) 0,
        gradientEnergy χ (fun y => u (t, y))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a, B, ha, _, _, hcont, hpower⟩ := original_CIV_gradient_power_bound hR hRr hρR
    hh hhhalf hC hε hK ha₁ hη hηquarter hu hp heq hdiv hE hbound hsource hχ hχrot hsχ hsgrad
  refine ⟨a, ha, ?_⟩
  apply scaled_time_integral_tendsto_zero ha.2 hsmall hcont
    (fun t _ => integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (derivativeSq_nonneg _ x)))
    (fun t ht => (hpower t ht).2)

/-- The angular-defect threshold is chosen before the fluid, cutoff,
annular price and anisotropic constants. Full CIV bounds still include
swirl and every first and second meridian derivative. -/
theorem exists_universal_cutoff_time_decay :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {u : VelocityField} {p : PressureField} {r ρ R C h K a₁ : ℝ},
      0 < R → R < r → ρ ≤ R → 0 < h → h < 1 / 2 → 0 ≤ C → 0 ≤ K → a₁ < 0 →
      ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r) →
      (∀ t ∈ Ioo (-(r ^ 2)) 0,
        ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r)) →
      (∀ t ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0) →
      (∀ t ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r, spatialDivergence u t y = 0) →
      (∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r), weightedDefect u z ≤ ε₀) →
      (∀ z : ProfilePoint,
        (z.1, pack z.2.1 0 z.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
        0 ≤ z.2.1 → ∀ i : Fin 3,
        |component (meanVelocity u) i z| ≤ C * (-z.1) ^ (-componentWeight h i) ∧
        (∀ j : Fin 2, |directional (spaceDirection j) (component (meanVelocity u) i) z| ≤
          C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
        (∀ j k : Fin 2, |directional (spaceDirection j)
          (directional (spaceDirection k) (component (meanVelocity u) i)) z| ≤
          C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2)))) →
      (∀ t ∈ Ico a₁ 0, ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
        ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K) →
      ∀ {χ : Space → ℝ}, ContDiff ℝ ∞ χ → (∀ θ y, χ (rot θ y) = χ y) →
        tsupport χ ⊆ closedBall (0 : Space) R →
        tsupport (gradient χ) ⊆ closedBall (0 : Space) R \ ball (0 : Space) ρ →
        ∃ a ∈ Ioo (-(r ^ 2)) 0,
          IntegrableOn (fun t => gradientEnergy χ (fun y => u (t, y))) (Ioo a 0) ∧
          Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ t in Ioo (-(ℓ ^ 2)) 0,
            gradientEnergy χ (fun y => u (t, y))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨η, ε₀, hη, hηquarter, hε₀, hparam⟩ :=
    CIVFullStretchingPayment.exists_universal_time_threshold
      (show (0 : ℝ) < 1 / 4 by norm_num) (show (0 : ℝ) < 1 / 64 by norm_num)
  refine ⟨ε₀, hε₀, ?_⟩
  intro u p r ρ R C h K a₁ hR hRr hρR hh hhhalf hC hK ha₁ hu hp heq hdiv hE hbound hsource
    χ hχ hχrot hsχ hsgrad
  have hprice := hparam ε₀ hε₀.le le_rfl
  norm_num only at hprice
  have hsmall : 2 * principalConstant (1 / 8) * (η + ε₀ + ε₀ ^ 2 + 32 * ε₀ ^ 4) < 1 / 2 := by
    linarith
  exact original_CIV_cutoff_time_decay hR hRr hρR hh hhhalf hC hε₀.le hK ha₁ hη hηquarter
    hsmall hu hp heq hdiv hE hbound hsource hχ hχrot hsχ hsgrad

end Mettapedia.FluidDynamics.NavierStokes.CIVScaledGradientTime
