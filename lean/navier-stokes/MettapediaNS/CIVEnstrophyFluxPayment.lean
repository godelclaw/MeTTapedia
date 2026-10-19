import MettapediaNS.CIVEnstrophyBalance
import MettapediaNS.CIVAnnularCutoffCosts

/-!
# Viscous payment of the actual enstrophy cutoff fluxes

The original annular C1 bound pays both complete cutoff terms. Vorticity
derivatives are absorbed by the actual bulk dissipation, rather than
bounded by an additional annular second-derivative hypothesis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVEnstrophyFluxPayment

open Set Filter Function MeasureTheory Metric InnerProductSpace
open _root_.NavierStokes.ProblemStatement (VelocityField coordinateVector)
open SwirlBudget CIVAngularCurl CIVAngularTensor CIVLocalQuadraticBound CIVCutoffDivCurl
open CIVEnstrophyBalance CIVAnnularCutoffCosts CIVWeightedCurlIBP
open EulerSmoothLimit EulerMeanHarmonic EulerMeanCutoffCurl EulerMeanSolenoidal
open scoped Topology ContDiff RealInnerProductSpace

local notation "D" => _root_.NavierStokes.PeriodicIntegration.spatialPartial

private theorem curl_sq_le_twice_derivativeSq (U : Space → Space) (x : Space) :
    ‖curlField U x‖ ^ 2 ≤ 2 * derivativeSq U x := by
  rw [← curlLinear_fderiv]
  simp only [curlLinear_apply, derivativeSq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp
  nlinarith [sq_nonneg ((fderiv ℝ U x (e 1)) 2 + (fderiv ℝ U x (e 2)) 1),
    sq_nonneg ((fderiv ℝ U x (e 2)) 0 + (fderiv ℝ U x (e 0)) 2),
    sq_nonneg ((fderiv ℝ U x (e 0)) 1 + (fderiv ℝ U x (e 1)) 0),
    sq_nonneg ((fderiv ℝ U x (e 0)) 0), sq_nonneg ((fderiv ℝ U x (e 1)) 1),
    sq_nonneg ((fderiv ℝ U x (e 2)) 2)]

/-- The dimensional curl price uses the true spatial operator norm. -/
theorem curl_sq_le_six_opNorm_sq (U : Space → Space) (x : Space) :
    ‖curlField U x‖ ^ 2 ≤ 6 * ‖fderiv ℝ U x‖ ^ 2 := by
  have h := CIVAnnularFieldBounds.derivativeSq_le_three_opNorm_sq U x
  linarith [curl_sq_le_twice_derivativeSq U x]

private theorem four_mul_young (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    4 * a * b ≤ δ * a ^ 2 + 4 / δ * b ^ 2 := by
  apply (mul_le_mul_iff_right₀ hδ).mp
  calc
    _ ≤ (δ * a ^ 2) * δ + 4 * b ^ 2 := by
      nlinarith [sq_nonneg (δ * a - 2 * b)]
    _ = _ := by field_simp

private theorem partial_zero {χ : Space → ℝ} {x : Space}
    (hx : x ∉ tsupport (gradient χ)) (i : Fin 3) : D i χ x = 0 := by
  have hz := congrArg (fun v : Space => v i) (image_eq_zero_of_notMem_tsupport hx)
  simpa only [gradient_coordinate, EulerVectorCalculus.partialDerivative,
    _root_.NavierStokes.PeriodicIntegration.spatialPartial, coordinateVector,
    PiLp.zero_apply] using hz

private theorem partial_gradient_integrable {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (i : Fin 3) :
    Integrable (fun x => (D i χ x) ^ 2) :=
  CIVCompactDivCurl.scalar_sq_integrable
    (_root_.NavierStokes.R3CompactEnergy.partial_smooth hχ i).continuous
    (hc.fderiv_apply ℝ (coordinateVector i))

/-- Viscosity pays the full diffusion flux with an arbitrary positive
share of the true enstrophy dissipation. Only annular first derivatives
of the original velocity enter the remaining literal cutoff cost. -/
theorem diffusionWork_bound {χ : Space → ℝ} {U : Space → Space} {K δ : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hU : ContDiff ℝ ∞ U)
    (hK : 0 ≤ K) (hδ : 0 < δ)
    (hD : ∀ x ∈ tsupport (gradient χ), ‖fderiv ℝ U x‖ ≤ K) :
    2 * |diffusionWork χ U| ≤ δ * vorticityGradientEnergy χ U +
      (24 / δ) * K ^ 2 * squareCost χ := by
  let W := curlField U
  have hW : ContDiff ℝ ∞ W := curlField_smooth hU
  let A := fun i : Fin 3 => fun x : Space =>
    D i (fun y => χ y ^ 2) x * ⟪W x, D i W x⟫_ℝ
  have hi (i : Fin 3) : Integrable (fun x => χ x ^ 2 * ‖D i W x‖ ^ 2) :=
    weighted_integrable hχ.continuous hc
      ((_root_.NavierStokes.R3CompactEnergy.partial_smooth hW i).continuous.norm.pow 2)
  have hAi (i : Fin 3) : Integrable (fun x => 2 * |A i x|) := by
    have hc2 : HasCompactSupport (fun x => χ x ^ 2) :=
      hc.comp_left (g := fun a : ℝ => a ^ 2) (by simp)
    have hA : Integrable (A i) :=
      _root_.NavierStokes.R3CompactIntegration.integrable_mul
        (_root_.NavierStokes.R3CompactEnergy.partial_smooth (hχ.pow 2) i).continuous
        (hW.continuous.inner
          (_root_.NavierStokes.R3CompactEnergy.partial_smooth hW i).continuous)
        (hc2.fderiv_apply ℝ _)
    exact hA.abs.const_mul 2
  have hpoint (i : Fin 3) (x : Space) : 2 * |A i x| ≤
      δ * (χ x ^ 2 * ‖D i W x‖ ^ 2) +
        (24 / δ) * K ^ 2 * (D i χ x) ^ 2 := by
    have hω : (D i χ x) ^ 2 * ‖W x‖ ^ 2 ≤
        (6 * K ^ 2) * (D i χ x) ^ 2 := by
      by_cases hx : x ∈ tsupport (gradient χ)
      · have hsq := (sq_le_sq₀ (norm_nonneg _) hK).2 (hD x hx)
        have hh : ‖W x‖ ^ 2 ≤ 6 * K ^ 2 :=
          (curl_sq_le_six_opNorm_sq U x).trans (by nlinarith)
        nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (D i χ x))]
      · simp [partial_zero hx i]
    have hinner := abs_real_inner_le_norm (W x) (D i W x)
    have hy := four_mul_young (|χ x| * ‖D i W x‖) (|D i χ x| * ‖W x‖) hδ
    have hprice := mul_le_mul_of_nonneg_left hω (show 0 ≤ 4 / δ by positivity)
    have ha : 2 * |A i x| ≤
        4 * (|χ x| * ‖D i W x‖) * (|D i χ x| * ‖W x‖) := by
      dsimp only [A, _root_.NavierStokes.PeriodicIntegration.spatialPartial]
      rw [cutoff_square_fderiv hχ, abs_mul, abs_mul, abs_mul]
      simp only [abs_two]
      have hh := mul_le_mul_of_nonneg_left hinner
        (show 0 ≤ 2 * (2 * |χ x| * |D i χ x|) by positivity)
      dsimp only [_root_.NavierStokes.PeriodicIntegration.spatialPartial] at hh
      convert! hh using 1 <;> ring
    simp only [mul_pow, sq_abs] at hy
    have he : (4 / δ) * ((6 * K ^ 2) * (D i χ x) ^ 2) =
        (24 / δ) * K ^ 2 * (D i χ x) ^ 2 := by ring
    nlinarith [ha.trans hy, hprice, he]
  have hb (i : Fin 3) : Integrable (fun x => δ * (χ x ^ 2 * ‖D i W x‖ ^ 2) +
      (24 / δ) * K ^ 2 * (D i χ x) ^ 2) :=
    ((hi i).const_mul δ).add
      ((partial_gradient_integrable hχ hc i).const_mul ((24 / δ) * K ^ 2))
  have hI (i : Fin 3) : 2 * |∫ x, A i x| ≤
      δ * (∫ x, χ x ^ 2 * ‖D i W x‖ ^ 2) +
        (24 / δ) * K ^ 2 * (∫ x, (D i χ x) ^ 2) := by
    calc
      _ ≤ 2 * ∫ x, |A i x| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
      _ = ∫ x, 2 * |A i x| := (integral_const_mul _ _).symm
      _ ≤ ∫ x, δ * (χ x ^ 2 * ‖D i W x‖ ^ 2) +
          (24 / δ) * K ^ 2 * (D i χ x) ^ 2 :=
        integral_mono (hAi i) (hb i) (hpoint i)
      _ = _ := by
        rw [integral_add ((hi i).const_mul δ)
          ((partial_gradient_integrable hχ hc i).const_mul ((24 / δ) * K ^ 2)),
          integral_const_mul, integral_const_mul]
  have hM : (∑ i : Fin 3, ∫ x, χ x ^ 2 * ‖D i W x‖ ^ 2) =
      vorticityGradientEnergy χ U := by
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [derivativeSq, Finset.mul_sum, W,
      _root_.NavierStokes.PeriodicIntegration.spatialPartial, e, coordinateVector]
  have hS : (∑ i : Fin 3, ∫ x, (D i χ x) ^ 2) = squareCost χ := by
    rw [← integral_finsetSum _ (fun i _ => partial_gradient_integrable hχ hc i)]
    apply integral_congr_ae
    filter_upwards [] with x
    exact (gradient_sq_eq_sum χ x).symm
  calc
    _ ≤ 2 * ∑ i : Fin 3, |∫ x, A i x| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ = ∑ i : Fin 3, 2 * |∫ x, A i x| := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin 3, (δ * (∫ x, χ x ^ 2 * ‖D i W x‖ ^ 2) +
        (24 / δ) * K ^ 2 * (∫ x, (D i χ x) ^ 2)) := Finset.sum_le_sum (fun i _ => hI i)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hM, hS]

/-- The complete cutoff transport uses the same original annular C1
price. The direction of the transport is not replaced by a sign claim. -/
theorem transportWork_bound {χ : Space → ℝ} {U : Space → Space} {K : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hK : 0 ≤ K)
    (hsource : ∀ x ∈ tsupport (gradient χ), ‖U x‖ ≤ K ∧ ‖fderiv ℝ U x‖ ≤ K) :
    |transportWork χ U| ≤ 12 * K ^ 3 * productCost χ := by
  have hi : Integrable (fun x => 12 * K ^ 3 * (|χ x| * ‖gradient χ x‖)) :=
    ((hχ.continuous.abs.mul (contDiff_gradient hχ).continuous.norm).integrable_of_hasCompactSupport
      hc.abs.mul_right).const_mul _
  have hp (x : Space) :
      ‖fderiv ℝ (fun y => χ y ^ 2) x (U x) * ‖curlField U x‖ ^ 2‖ ≤
        12 * K ^ 3 * (|χ x| * ‖gradient χ x‖) := by
    rw [cutoff_square_fderiv hχ, Real.norm_eq_abs, abs_mul,
      abs_mul, abs_mul, abs_pow, abs_norm]
    simp only [abs_two]
    have hgrad : |fderiv ℝ χ x (U x)| ≤ ‖gradient χ x‖ * ‖U x‖ := by
      rw [← inner_gradient_left]
      exact abs_real_inner_le_norm _ _
    by_cases hx : x ∈ tsupport (gradient χ)
    · have h := hsource x hx
      have hs := (sq_le_sq₀ (norm_nonneg _) hK).2 h.2
      have hω : ‖curlField U x‖ ^ 2 ≤ 6 * K ^ 2 :=
        (curl_sq_le_six_opNorm_sq U x).trans (by nlinarith)
      have hgrad' := hgrad.trans (mul_le_mul_of_nonneg_left h.1 (norm_nonneg _))
      have hh := mul_le_mul hgrad' hω (sq_nonneg _) (by positivity)
      have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * |χ x| by positivity)
      nlinarith [hh']
    · rw [image_eq_zero_of_notMem_tsupport hx] at hgrad ⊢
      have hz : fderiv ℝ χ x (U x) = 0 := abs_eq_zero.mp (by simpa using hgrad)
      simp [hz]
  have hh := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hp)
  rw [integral_const_mul] at hh
  exact hh

/-- Both cutoff fluxes of the original local fluid are paid by one
actual annular C1 bound and its own vorticity dissipation. A common smooth
extension is used only for integration, with no exterior PDE assumption. -/
theorem original_flux_bounds {u : VelocityField} {a b r t ρ R K δ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hsource : ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
      ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hsgrad : tsupport (gradient χ) ⊆ closedBall (0 : Space) R \ ball (0 : Space) ρ) :
    let U := fun y => u (t, y)
    2 * |diffusionWork χ U| ≤ δ * vorticityGradientEnergy χ U +
      (24 / δ) * K ^ 2 * squareCost χ ∧
    |transportWork χ U| ≤ 12 * K ^ 3 * productCost χ := by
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
  have hGS (x : Space) (hx : x ∈ tsupport (gradient χ)) :
      ‖G x‖ ≤ K ∧ ‖fderiv ℝ G x‖ ≤ K := by
    have hxR := (hsgrad hx).1
    rw [← (hjet x hxR).eq_of_nhds, ← (hjet x hxR).fderiv_eq]
    exact hsource x (hsgrad hx)
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Space) R).of_isClosed_subset (isClosed_tsupport _) hsχ
  have hs : ∀ x ∈ tsupport χ, U =ᶠ[𝓝 x] G := fun x hx => hjet x (hsχ hx)
  have hd := diffusionWork_bound hχ hc hG hK hδ (fun x hx => (hGS x hx).2)
  have ht' := transportWork_bound hχ hc hK hGS
  rw [← diffusionWork_congr hχ hs, ← vorticityGradientEnergy_congr hs] at hd
  rw [← transportWork_congr hχ hs] at ht'
  exact ⟨hd, ht'⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVEnstrophyFluxPayment
