import MettapediaNS.CIVLocalVorticityEquation
import MettapediaNS.CIVFullStretchingPayment
import NavierStokes.R3LocalEnergyEvolution

/-!
# The actual localized enstrophy balance and its complete cutoff work

The spatial identities require incompressibility only on the cutoff
support. A smooth extension is not required to satisfy any equation or
divergence condition outside the original physical neighbourhood.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVEnstrophyBalance

open Set Filter Function MeasureTheory Metric InnerProductSpace
open _root_.NavierStokes.ProblemStatement
  (VelocityField PressureField temporalDerivative spatialDerivative spatialDivergence coordinateVector)
open SwirlBudget CIVAngularCurl CIVAngularTensor CIVLocalQuadraticBound CIVCutoffDivCurl
open CIVLocalVorticityEquation CIVWeightedCurlIBP
open EulerSmoothLimit EulerVectorCalculus EulerMeanVectorIdentities
open scoped Topology ContDiff Laplacian RealInnerProductSpace

local notation "D" => _root_.NavierStokes.PeriodicIntegration.spatialPartial

private theorem compact_square {χ : Space → ℝ} (hc : HasCompactSupport χ) :
    HasCompactSupport (fun x => χ x ^ 2) := by
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport χ)
  intro x hx
  by_contra hn
  exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])

def diffusionWork (χ : Space → ℝ) (U : Space → Space) : ℝ :=
  _root_.NavierStokes.R3CompactEnergy.diffusionFlux (fun x => χ x ^ 2) (curlField U)

def transportWork (χ : Space → ℝ) (U : Space → Space) : ℝ :=
  _root_.NavierStokes.R3CompactEnergy.transportFlux (fun x => χ x ^ 2) (curlField U) U

/-- Transport cancels in the bulk using only local incompressibility.
The entire cutoff transport is retained. -/
theorem weighted_transport_on_support {χ : Space → ℝ} {W V : Space → Space}
    (hχ : ContDiff ℝ ∞ χ) (hW : ContDiff ℝ ∞ W) (hV : ContDiff ℝ ∞ V)
    (hc : HasCompactSupport χ)
    (hd : ∀ x ∈ tsupport χ, (∑ i : Fin 3, D i V x i) = 0) :
    2 * (∫ x, χ x ^ 2 * ⟪W x, fderiv ℝ W x (V x)⟫_ℝ) =
      -(∫ x, fderiv ℝ (fun y => χ y ^ 2) x (V x) * ‖W x‖ ^ 2) := by
  let f := fun x => χ x ^ 2 * ‖W x‖ ^ 2
  have hf : ContDiff ℝ ∞ f := (hχ.pow 2).mul (hW.norm_sq ℝ)
  have hfc : HasCompactSupport f := (compact_square hc).mul_right
  have hh := _root_.NavierStokes.R3CompactEnergy.integral_directional hf hV hfc
  have hz (x : Space) : f x * ∑ i : Fin 3, D i V x i = 0 := by
    by_cases hx : x ∈ tsupport χ
    · rw [hd x hx, mul_zero]
    · simp [f, image_eq_zero_of_notMem_tsupport hx]
  simp only [hz, integral_zero, neg_zero] at hh
  have he (x : Space) : fderiv ℝ f x (V x) =
      fderiv ℝ (fun y => χ y ^ 2) x (V x) * ‖W x‖ ^ 2 +
        2 * (χ x ^ 2 * ⟪W x, fderiv ℝ W x (V x)⟫_ℝ) := by
    change (fderiv ℝ ((fun y => χ y ^ 2) * (fun y => ‖W y‖ ^ 2)) x) (V x) = _
    rw [((hχ.pow 2).differentiable (by simp) x).hasFDerivAt.mul
      ((hW.norm_sq ℝ).differentiable (by simp) x).hasFDerivAt |>.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [_root_.NavierStokes.PeriodicUniqueness.fderiv_normsq hW]
    ring
  have hdc : HasCompactSupport (fun x => fderiv ℝ (fun y => χ y ^ 2) x (V x)) := by
    apply HasCompactSupport.intro ((compact_square hc).fderiv (𝕜 := ℝ))
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx]
    rfl
  have hI : Integrable (fun x => fderiv ℝ (fun y => χ y ^ 2) x (V x) * ‖W x‖ ^ 2) :=
    _root_.NavierStokes.R3CompactIntegration.integrable_mul
      (((hχ.pow 2).continuous_fderiv (by simp)).clm_apply hV.continuous)
      (hW.continuous.norm.pow 2) hdc
  have hJ : Integrable (fun x => χ x ^ 2 * ⟪W x, fderiv ℝ W x (V x)⟫_ℝ) :=
    weighted_integrable hχ.continuous hc
      (hW.continuous.inner ((hW.continuous_fderiv (by simp)).clm_apply hV.continuous))
  simp_rw [he] at hh
  rw [integral_add hI (hJ.const_mul 2), integral_const_mul] at hh
  linarith

private theorem dissipation_eq {χ : Space → ℝ} {U : Space → Space}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hU : ContDiff ℝ ∞ U) :
    _root_.NavierStokes.R3CompactEnergy.dissipation (fun x => χ x ^ 2) (curlField U) =
      vorticityGradientEnergy χ U := by
  have hω := curlField_smooth hU
  have hi (i : Fin 3) : Integrable (fun x => χ x ^ 2 * ‖D i (curlField U) x‖ ^ 2) :=
    weighted_integrable hχ.continuous hc
      ((_root_.NavierStokes.R3CompactEnergy.partial_smooth hω i).continuous.norm.pow 2)
  unfold _root_.NavierStokes.R3CompactEnergy.dissipation vorticityGradientEnergy derivativeSq
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [Finset.mul_sum, _root_.NavierStokes.PeriodicIntegration.spatialPartial, e, coordinateVector]

/-- A globally smooth representative needs the physical vorticity
equation only on the cutoff support. -/
theorem enstrophy_hasDerivAt_on_support {u : VelocityField} {χ : Space → ℝ} {t : ℝ}
    (hu : ContDiff ℝ ∞ u) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hd : ∀ x ∈ tsupport χ, spatialDivergence u t x = 0)
    (heq : ∀ x ∈ tsupport χ, temporalDerivative (curlVelocity u) t x =
      Δ (fun y => curlVelocity u (t, y)) x +
        fderiv ℝ (fun y => u (t, y)) x (curlVelocity u (t, x)) -
        fderiv ℝ (fun y => curlVelocity u (t, y)) x (u (t, x))) :
    HasDerivAt (fun s => vorticityEnergy χ (fun y => u (s, y)))
      (2 * quadraticStretching χ (fun y => u (t, y)) (fun y => u (t, y)) -
        2 * vorticityGradientEnergy χ (fun y => u (t, y)) -
        2 * diffusionWork χ (fun y => u (t, y)) + transportWork χ (fun y => u (t, y))) t := by
  let U := fun y => u (t, y)
  let W := curlField U
  have hU : ContDiff ℝ ∞ U := hu.comp (contDiff_const.prodMk contDiff_id)
  have hW : ContDiff ℝ ∞ W := curlField_smooth hU
  have hω : ContDiff ℝ ∞ (curlVelocity u) := curlVelocity_smooth hu
  have hder := _root_.NavierStokes.R3LocalEnergyEvolution.energy_hasDerivAt
    isOpen_univ (hχ.pow 2) (compact_square hc) hω.contDiffOn (mem_univ t)
  change HasDerivAt (fun s => vorticityEnergy χ (fun y => u (s, y)))
    (2 * ∫ x, χ x ^ 2 * ⟪W x, temporalDerivative (curlVelocity u) t x⟫_ℝ) t at hder
  have hiL : Integrable (fun x => χ x ^ 2 * ⟪W x, Δ W x⟫_ℝ) :=
    weighted_integrable hχ.continuous hc
      (hW.continuous.inner (vector_laplacian_smooth W hW).continuous)
  have hiS : Integrable (fun x => χ x ^ 2 * ⟪W x, fderiv ℝ U x (W x)⟫_ℝ) :=
    weighted_integrable hχ.continuous hc
      (hW.continuous.inner ((hU.continuous_fderiv (by simp)).clm_apply hW.continuous))
  have hiT : Integrable (fun x => χ x ^ 2 * ⟪W x, fderiv ℝ W x (U x)⟫_ℝ) :=
    weighted_integrable hχ.continuous hc
      (hW.continuous.inner ((hW.continuous_fderiv (by simp)).clm_apply hU.continuous))
  have hsplit : (∫ x, χ x ^ 2 * ⟪W x, temporalDerivative (curlVelocity u) t x⟫_ℝ) =
      (∫ x, χ x ^ 2 * ⟪W x, Δ W x⟫_ℝ) +
        (∫ x, χ x ^ 2 * ⟪W x, fderiv ℝ U x (W x)⟫_ℝ) -
        ∫ x, χ x ^ 2 * ⟪W x, fderiv ℝ W x (U x)⟫_ℝ := by
    have hA := integral_add hiL hiS
    have hS := integral_sub (hiL.add hiS) hiT
    simp only [Pi.add_apply] at hA hS
    rw [← hA, ← hS]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport χ
    · rw [heq x hx]
      simp only [U, W, curlVelocity, inner_add_right, inner_sub_right]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hLap := _root_.NavierStokes.R3CompactEnergy.weighted_laplacian
    (hχ.pow 2) hW (compact_square hc)
  have heL (x : Space) : (∑ i : Fin 3, D i (D i W) x) = Δ W x :=
    (congrFun (vector_laplacian_eq_sum W hW) x).symm
  simp only [heL] at hLap
  have hTrans := weighted_transport_on_support hχ hW hU hc (fun x hx => hd x hx)
  have hD := dissipation_eq hχ hc hU
  rw [hsplit, hLap, hD] at hder
  convert! hder using 1
  dsimp only [quadraticStretching, diffusionWork, transportWork,
    _root_.NavierStokes.R3CompactEnergy.transportFlux, U, W] at hTrans ⊢
  linarith

/-- Differentiating the squared cutoff retains its factor two. -/
theorem cutoff_square_fderiv {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (x v : Space) :
    fderiv ℝ (fun y => χ y ^ 2) x v = 2 * χ x * fderiv ℝ χ x v := by
  rw [((hχ.differentiable (by simp) x).hasFDerivAt.pow 2).fderiv]
  simp

private theorem curl_germ {U V : Space → Space} {x : Space} (h : U =ᶠ[𝓝 x] V) :
    curlField U =ᶠ[𝓝 x] curlField V := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [← curlLinear_fderiv, ← curlLinear_fderiv, hy]

private theorem stretching_congr {χ : Space → ℝ} {U V : Space → Space}
    (h : ∀ x ∈ tsupport χ, U =ᶠ[𝓝 x] V) :
    quadraticStretching χ U U = quadraticStretching χ V V := by
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ tsupport χ
  · rw [(curl_germ (h x hx)).eq_of_nhds, (h x hx).fderiv_eq]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Matching velocity germs on the cutoff support preserve the full
diffusion work, including the vorticity derivatives. -/
theorem diffusionWork_congr {χ : Space → ℝ} {U V : Space → Space}
    (hχ : ContDiff ℝ ∞ χ) (h : ∀ x ∈ tsupport χ, U =ᶠ[𝓝 x] V) :
    diffusionWork χ U = diffusionWork χ V := by
  unfold diffusionWork _root_.NavierStokes.R3CompactEnergy.diffusionFlux
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [] with x
  dsimp only [_root_.NavierStokes.PeriodicIntegration.spatialPartial]
  rw [cutoff_square_fderiv hχ]
  by_cases hx : x ∈ tsupport χ
  · rw [(curl_germ (h x hx)).eq_of_nhds, (curl_germ (h x hx)).fderiv_eq]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Matching velocity germs on the cutoff support preserve the full
transport work. -/
theorem transportWork_congr {χ : Space → ℝ} {U V : Space → Space}
    (hχ : ContDiff ℝ ∞ χ) (h : ∀ x ∈ tsupport χ, U =ᶠ[𝓝 x] V) :
    transportWork χ U = transportWork χ V := by
  unfold transportWork _root_.NavierStokes.R3CompactEnergy.transportFlux
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [cutoff_square_fderiv hχ]
  by_cases hx : x ∈ tsupport χ
  · rw [(h x hx).eq_of_nhds, (curl_germ (h x hx)).eq_of_nhds]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Actual localized enstrophy of the original local unforced fluid.
The same common neighbourhood preserves nearby energy curves, true curl
derivatives and all cutoff work. No exterior fluid equation is assumed. -/
theorem original_enstrophy_hasDerivAt {u : VelocityField} {p : PressureField}
    {a b r t R : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (hp : ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    (heq : ∀ y ∈ ball (0 : Space) r,
      _root_.NavierStokes.ProblemStatement.navierStokesResidual u p t y = 0)
    (hdiv : ∀ y ∈ ball (0 : Space) r, spatialDivergence u t y = 0)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R) :
    HasDerivAt (fun s => vorticityEnergy χ (fun y => u (s, y)))
      (2 * quadraticStretching χ (fun y => u (t, y)) (fun y => u (t, y)) -
        2 * vorticityGradientEnergy χ (fun y => u (t, y)) -
        2 * diffusionWork χ (fun y => u (t, y)) + transportWork χ (fun y => u (t, y))) t := by
  let α := (a + t) / 2
  let β := (t + b) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hab : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hαt : α < t := by dsimp [α]; linarith [ht.1]
  have htβ : t < β := by dsimp [β]; linarith [ht.2]
  obtain ⟨O, ho, hi, _, _, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension (⊤ : ℕ∞) hu ha hab hb hR hRr
  have hcurl := curlVelocity_eqOn ho hug
  have hjet (s : ℝ) (hs : s ∈ Icc α β) (x : Space) (hx : x ∈ closedBall (0 : Space) R) :
      u =ᶠ[𝓝 (s, x)] g :=
    Filter.mem_of_superset (ho.mem_nhds (hi ⟨hs, hx⟩)) (fun _ h => hug h)
  have hωjet (s : ℝ) (hs : s ∈ Icc α β) (x : Space) (hx : x ∈ closedBall (0 : Space) R) :
      curlVelocity u =ᶠ[𝓝 (s, x)] curlVelocity g :=
    Filter.mem_of_superset (ho.mem_nhds (hi ⟨hs, hx⟩)) (fun _ h => hcurl h)
  have hspatial (s : ℝ) (hs : s ∈ Icc α β) (x : Space) (hx : x ∈ closedBall (0 : Space) R) :
      (fun y => u (s, y)) =ᶠ[𝓝 x] fun y => g (s, y) :=
    (hjet s hs x hx).comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have htI : t ∈ Icc α β := ⟨hαt.le, htβ.le⟩
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Space) R).of_isClosed_subset (isClosed_tsupport _) hsχ
  have hdg : ∀ x ∈ tsupport χ, spatialDivergence g t x = 0 := by
    intro x hx
    rw [← CIVAngularLocal.divergence_congr_of_eventuallyEq (hjet t htI x (hsχ hx))]
    exact hdiv x (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hsχ hx)).trans_lt hRr))
  have hvg : ∀ x ∈ tsupport χ, temporalDerivative (curlVelocity g) t x =
      Δ (fun y => curlVelocity g (t, y)) x +
        fderiv ℝ (fun y => g (t, y)) x (curlVelocity g (t, x)) -
        fderiv ℝ (fun y => curlVelocity g (t, y)) x (g (t, x)) := by
    intro x hx
    have hxR := hsχ hx
    have hxr : x ∈ ball (0 : Space) r :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hxR).trans_lt hRr)
    have horig := original_vorticity_equation hu hp ht (mem_ball_zero_iff.mp hxr) heq (hdiv x hxr)
    have hωt : (fun s => curlVelocity u (s, x)) =ᶠ[𝓝 t] fun s => curlVelocity g (s, x) :=
      (hωjet t htI x hxR).comp_tendsto (continuous_id.prodMk continuous_const).continuousAt.tendsto
    have hωx : (fun y => curlVelocity u (t, y)) =ᶠ[𝓝 x] fun y => curlVelocity g (t, y) :=
      (hωjet t htI x hxR).comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
    have hux := hspatial t htI x hxR
    have hLap : Δ (fun y => curlVelocity u (t, y)) x = Δ (fun y => curlVelocity g (t, y)) x :=
      (InnerProductSpace.laplacian_congr_nhds hωx).eq_of_nhds
    have hcalc := horig.congr_of_eventuallyEq hωt.symm
    rw [hLap, hux.fderiv_eq, hωx.fderiv_eq, hωx.eq_of_nhds, hux.eq_of_nhds] at hcalc
    exact hcalc.deriv
  have hcalc := enstrophy_hasDerivAt_on_support hg hχ hc hdg hvg
  have hs : ∀ x ∈ tsupport χ, (fun y => u (t, y)) =ᶠ[𝓝 x] fun y => g (t, y) :=
    fun x hx => hspatial t htI x (hsχ hx)
  rw [← stretching_congr hs, ← vorticityGradientEnergy_congr hs,
    ← diffusionWork_congr hχ hs, ← transportWork_congr hχ hs] at hcalc
  have hcurve : (fun s => vorticityEnergy χ (fun y => u (s, y))) =ᶠ[𝓝 t]
      fun s => vorticityEnergy χ (fun y => g (s, y)) := by
    filter_upwards [Icc_mem_nhds hαt htβ] with s hs
    exact vorticityEnergy_congr (fun x hx => hspatial s hs x (hsχ hx))
  exact hcalc.congr_of_eventuallyEq hcurve

end Mettapedia.FluidDynamics.NavierStokes.CIVEnstrophyBalance
