import MettapediaNS.CIVEnstrophyGronwall
import MettapediaNS.CIVMeridionalSmallness

/-!
# Physical velocity-gradient bounds from the same local fluid

Compact div-curl recovers the actual spatial gradient from vorticity.
Its cutoff remainder is paid by the original annular velocity bound.
The CIV consumer derives the required meridional smallness from the full
anisotropic geometry, rather than assuming another interior observation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVEnstrophyGradient

open Set Filter Function MeasureTheory Metric InnerProductSpace
open _root_.NavierStokes.ProblemStatement
  (VelocityField PressureField navierStokesResidual spatialDivergence spatialDerivative coordinateVector)
open _root_.NavierStokes.AxisymmetricFields (ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open SwirlBudget CIVAngularEquation CIVAngularSmooth CIVAngularCurl CIVAngularTensor
open CIVLocalQuadraticBound CIVCutoffDivCurl CIVWeightedAngularTensor CIVWeightedCurlIBP
open CIVAnnularPerturbation CIVAnnularCutoffCosts CIVEnstrophyGronwall CIVWeightedPerturbation
open CIVRecedingPhysicalObservers CIVComponentRescaling CIVActualCirculation
open CIVMeridionalSmallness CIVCirculation CIVPartialDiffusion
open EulerSmoothLimit EulerMeanSolenoidal EulerMeanCutoffCurl EulerMeanVectorIdentities
open scoped Topology ContDiff

/-- The actual squared spatial derivative in the three-dimensional
Cartesian basis, observed with the same squared cutoff. -/
def gradientEnergy (χ : Space → ℝ) (U : Space → Space) : ℝ :=
  ∫ x, χ x ^ 2 * derivativeSq U x

private theorem gradientEnergy_congr {χ : Space → ℝ} {U G : Space → Space}
    (h : ∀ x ∈ tsupport χ, U =ᶠ[𝓝 x] G) : gradientEnergy χ U = gradientEnergy χ G := by
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ tsupport χ
  · simp only [derivativeSq, (h x hx).fderiv_eq]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem global_gradientEnergy_continuous {g : VelocityField} {χ : Space → ℝ} {R : ℝ}
    (hg : ContDiff ℝ ∞ g) (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R) :
    Continuous (fun t => gradientEnergy χ (fun y => g (t, y))) := by
  let A := fun q : ℝ × Space =>
    (fderiv ℝ g q).comp (ContinuousLinearMap.inr ℝ ℝ Space)
  let H := fun q : ℝ × Space => χ q.2 ^ 2 * ∑ i : Fin 3, ‖A q (e i)‖ ^ 2
  have hA : Continuous A := (hg.continuous_fderiv (by simp)).clm_comp continuous_const
  have hH : Continuous H := ((hχ.continuous.comp continuous_snd).pow 2).mul
    (continuous_finsetSum _ (fun i _ => (hA.clm_apply continuous_const).norm.pow 2))
  have he : (fun t => gradientEnergy χ (fun y => g (t, y))) = fun t => ∫ x, H (t, x) := by
    funext t
    apply integral_congr_ae
    filter_upwards [] with x
    have hs := Euler.ComparatorBridge.fderiv_spatial_slice (hg.differentiable (by simp) (t, x))
    simp only [derivativeSq, hs, H, A]
  rw [he]
  have hc := _root_.NavierStokes.R3CompactParametricIntegral.integral_continuousOn_open
    isOpen_univ (isCompact_closedBall (0 : Space) R) hH.continuousOn
    (fun t _ x hx => by
      have hn : x ∉ tsupport χ := fun h => hx (hsχ h)
      simp [H, image_eq_zero_of_notMem_tsupport hn])
  exact continuousOn_univ.mp hc

/-- The original localized gradient energy is continuous at every
preterminal time. A common joint extension identifies the complete
nearby energy curves, including their actual spatial derivatives. -/
theorem original_gradientEnergy_continuousAt {u : VelocityField} {a b r t R : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R) :
    ContinuousAt (fun s => gradientEnergy χ (fun y => u (s, y))) t := by
  let α := (a + t) / 2
  let β := (t + b) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hab : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hta : α < t := by dsimp [α]; linarith [ht.1]
  have htb : t < β := by dsimp [β]; linarith [ht.2]
  obtain ⟨O, ho, hi, _, _, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension (⊤ : ℕ∞) hu ha hab hb hR hRr
  have hcurve : (fun s => gradientEnergy χ (fun y => u (s, y))) =ᶠ[𝓝 t]
      fun s => gradientEnergy χ (fun y => g (s, y)) := by
    filter_upwards [Icc_mem_nhds hta htb] with s hs
    apply gradientEnergy_congr
    intro x hx
    have hj : u =ᶠ[𝓝 (s, x)] g :=
      Filter.mem_of_superset (ho.mem_nhds (hi ⟨hs, hsχ hx⟩)) (fun _ h => hug h)
    exact hj.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
  exact (global_gradientEnergy_continuous hg hχ hsχ).continuousAt.congr_of_eventuallyEq hcurve

/-- Integrability and div-curl recovery of the original gradient use
only local solenoidality and the original annular velocity bound. -/
theorem original_gradient_estimate {u : VelocityField} {a b r t ρ R K : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r) (hK : 0 ≤ K)
    (hdiv : ∀ x ∈ ball (0 : Space) r, spatialDivergence u t x = 0)
    (hsource : ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ, ‖u (t, x)‖ ≤ K)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hsgrad : tsupport (gradient χ) ⊆ closedBall (0 : Space) R \ ball (0 : Space) ρ) :
    let U := fun y => u (t, y)
    Integrable (fun x => χ x ^ 2 * derivativeSq U x) ∧
    gradientEnergy χ U ≤ 4 * vorticityEnergy χ U + 8 * K ^ 2 * squareCost χ := by
  let α := (a + t) / 2
  let β := (t + b) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hab : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hta : α ≤ t := by dsimp [α]; linarith [ht.1]
  have htb : t ≤ β := by dsimp [β]; linarith [ht.2]
  obtain ⟨O, ho, hi, _, _, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension (⊤ : ℕ∞) hu ha hab hb hR hRr
  let U := fun y => u (t, y)
  let G := fun y => g (t, y)
  have hG : ContDiff ℝ ∞ G := hg.comp (contDiff_const.prodMk contDiff_id)
  have hjet (x : Space) (hx : x ∈ closedBall (0 : Space) R) : U =ᶠ[𝓝 x] G := by
    have hm : ∀ᶠ y in 𝓝 x, (t, y) ∈ O :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (ho.mem_nhds (hi ⟨⟨hta, htb⟩, hx⟩))
    exact hm.mono (fun _ hy => hug hy)
  have hs : ∀ x ∈ tsupport χ, U =ᶠ[𝓝 x] G := fun x hx => hjet x (hsχ hx)
  have hdivG (x : Space) (hx : x ∈ tsupport χ) : divergence G x = 0 := by
    rw [divergence_eq_coordinate_sum, ← (hs x hx).fderiv_eq]
    exact hdiv x (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hsχ hx)).trans_lt hRr))
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Space) R).of_isClosed_subset (isClosed_tsupport _) hsχ
  have hfun : (fun x => χ x ^ 2 * derivativeSq U x) =
      (fun x => χ x ^ 2 * derivativeSq G x) := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · simp only [derivativeSq, (hs x hx).fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hGI : Integrable (fun x => χ x ^ 2 * derivativeSq U x) := by
    rw [hfun]
    exact weighted_integrable hχ.continuous hc (continuous_derivativeSq (hG.of_le (by simp)))
  have hS : Integrable (fun x => ‖gradient χ x‖ ^ 2) :=
    CIVCompactDivCurl.vector_sq_integrable (contDiff_gradient hχ).continuous
      (compactSupport_gradient hc)
  have hcost : (∫ x, ‖gradient χ x‖ ^ 2 * ‖G x‖ ^ 2) ≤ K ^ 2 * squareCost χ := by
    have hiG := remainder_integrable hχ hc hG.continuous
    have hpoint (x : Space) : ‖gradient χ x‖ ^ 2 * ‖G x‖ ^ 2 ≤
        K ^ 2 * ‖gradient χ x‖ ^ 2 := by
      by_cases hx : x ∈ tsupport (gradient χ)
      · have hh : ‖G x‖ ≤ K := by
          rw [← (hjet x (hsgrad hx).1).eq_of_nhds]
          exact hsource x (hsgrad hx)
        have hsq := (sq_le_sq₀ (norm_nonneg _) hK).2 hh
        nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖gradient χ x‖)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hh := integral_mono hiG (hS.const_mul (K ^ 2)) hpoint
    rw [integral_const_mul] at hh
    exact hh
  have hbound := weighted_derivativeSq_le χ G hχ hc hG hdivG
  have hgrad : gradientEnergy χ U = gradientEnergy χ G :=
    congrArg (fun f : Space → ℝ => ∫ x : Space, f x) hfun
  change gradientEnergy χ G ≤ 4 * vorticityEnergy χ G +
    8 * (∫ x, ‖gradient χ x‖ ^ 2 * ‖G x‖ ^ 2) at hbound
  rw [← hgrad, ← vorticityEnergy_congr hs] at hbound
  exact ⟨hGI, by linarith⟩

/-- One finite terminal allowance controls the genuine velocity
gradient. Its integrability is proved, not encoded by a default integral. -/
theorem original_gradient_power_bound {u : VelocityField} {p : PressureField}
    {a₀ a r ρ R η ε K : ℝ}
    (ha : a₀ < a) (ha0 : a < 0) (hR : 0 < R) (hRr : R < r) (hρR : ρ ≤ R)
    (hη : 0 ≤ η) (hηquarter : η ≤ 1 / 4) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a₀ 0 r))
    (hp : ∀ t ∈ Ioo a₀ 0,
      ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (heq : ∀ t ∈ Ioo a₀ 0, ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0)
    (hdiv : ∀ t ∈ Ioo a₀ 0, ∀ y ∈ ball (0 : Space) r, spatialDivergence u t y = 0)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder a₀ 0 r), weightedDefect u z ≤ ε)
    (hsize : ∀ t ∈ Ico a 0, ∀ x ∈ closedBall (0 : Space) R,
      (-t) * physicalMeridionalSize (meanVelocity u)
        (t, (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2)) ≤ η)
    (hsource : ∀ t ∈ Ico a 0, ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
      ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχrot : ∀ θ y, χ (rot θ y) = χ y)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hsgrad : tsupport (gradient χ) ⊆ closedBall (0 : Space) R \ ball (0 : Space) ρ) :
    let β := 2 * principalConstant (1 / 8) * (η + ε + ε ^ 2 + 32 * ε ^ 4)
    ∃ B : ℝ, 0 ≤ B ∧
      ContinuousOn (fun t => gradientEnergy χ (fun y => u (t, y))) (Ico a 0) ∧
      ∀ t ∈ Ico a 0,
      Integrable (fun x => χ x ^ 2 * derivativeSq (fun y => u (t, y)) x) ∧
      gradientEnergy χ (fun y => u (t, y)) ≤ B * (-t) ^ (-β) := by
  obtain ⟨B, hB, hY⟩ := original_power_bound ha ha0 hR hRr hρR hη hηquarter hε hK
    hu hp heq hdiv hE hsize hsource hχ hχrot hsχ hsgrad
  refine ⟨8 * B, mul_nonneg (by norm_num) hB, ?_, ?_⟩
  · intro t ht
    exact (original_gradientEnergy_continuousAt hu ⟨ha.trans_le ht.1, ht.2⟩ hR hRr hχ hsχ).continuousWithinAt
  intro t ht
  have ht' : t ∈ Ioo a₀ 0 := ⟨ha.trans_le ht.1, ht.2⟩
  have hg := original_gradient_estimate hu ht' hR hRr hK (hdiv t ht')
    (fun x hx => (hsource t ht x hx).1) hχ hsχ hsgrad
  have hY0 : 0 ≤ vorticityEnergy χ (fun y => u (t, y)) :=
    integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hKL : 0 ≤ K ^ 3 * productCost χ :=
    mul_nonneg (pow_nonneg hK _) (productCost_nonneg χ)
  refine ⟨hg.1, ?_⟩
  have hbound := hY t ht
  dsimp only [annularAllowance] at hbound
  dsimp only at hg
  nlinarith [hg.2]

/-- Full CIV geometry supplies the meridional observation on one late
interval. The original angular defect and original annular C1 bound
remain unchanged. Suitability and terminal pressure are separate inputs
to the later local regularity conclusion. -/
theorem original_CIV_gradient_power_bound {u : VelocityField} {p : PressureField}
    {r ρ R C h ε K a₁ η : ℝ}
    (hR : 0 < R) (hRr : R < r) (hρR : ρ ≤ R)
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hK : 0 ≤ K) (ha₁ : a₁ < 0) (hη : 0 < η) (hηquarter : η ≤ 1 / 4)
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
    let β := 2 * principalConstant (1 / 8) * (η + ε + ε ^ 2 + 32 * ε ^ 4)
    ∃ a B : ℝ, a ∈ Ioo (-(r ^ 2)) 0 ∧ a₁ < a ∧ 0 ≤ B ∧
      ContinuousOn (fun t => gradientEnergy χ (fun y => u (t, y))) (Ico a 0) ∧
      ∀ t ∈ Ico a 0,
      Integrable (fun x => χ x ^ 2 * derivativeSq (fun y => u (t, y)) x) ∧
      gradientEnergy χ (fun y => u (t, y)) ≤ B * (-t) ^ (-β) := by
  obtain ⟨τ, hτ, hsmall⟩ := original_uniform_meridional_smallness hu hp heq
    (fun z hz => hdiv z.1 hz.1 z.2 hz.2) hE hε hbound hh hhhalf hR.le hRr hC η hη
  let a := max τ a₁ / 2
  have hmax : max τ a₁ < 0 := max_lt hτ.2 ha₁
  have hma : max τ a₁ < a := by dsimp [a]; linarith
  have ha0 : a < 0 := by dsimp [a]; linarith
  have hτa : τ < a := (le_max_left _ _).trans_lt hma
  have ha₁a : a₁ < a := (le_max_right _ _).trans_lt hma
  have ha : -(r ^ 2) < a := hτ.1.trans hτa
  obtain ⟨B, hB, hcont, hpower⟩ := original_gradient_power_bound ha ha0 hR hRr hρR hη.le hηquarter
    hε hK hu hp heq hdiv hE
    (fun t ht x hx => (hsmall t ⟨hτa.trans_le ht.1, ht.2⟩ x hx).le)
    (fun t ht => hsource t ⟨ha₁a.le.trans ht.1, ht.2⟩) hχ hχrot hsχ hsgrad
  exact ⟨a, B, ⟨ha, ha0⟩, ha₁a, hB, hcont, hpower⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVEnstrophyGradient
