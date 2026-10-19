import MettapediaNS.CIVMeridionalEnergy
import MettapediaNS.CIVQuadraticAbsorption
import MettapediaNS.CIVLocalDivCurl

/-!
# Meridional derivative recovery for the original local angular mean

One extension agrees with the actual mean and its meridional component
on a common open, reflection-invariant neighbourhood of the inner ball.
It needs no fluid equation elsewhere. The true vorticity contractions
then pay the meridional div-curl estimates with universal coefficients.
All cutoff remainders remain attached to the original projected field.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVLocalMeridional

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
  (VelocityField SpaceTime spatialDivergence spatialDerivative coordinateVector)
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularEquation CIVAngularLocal CIVAngularSmooth
open CIVAngularCurl CIVAngularTensor CIVMeridionalReflection CIVMeridionalEnergy
open CIVLocalQuadraticBound CIVQuadraticAbsorption CIVCutoffDivCurl CIVSecondDivCurl
open EulerSmoothLimit EulerMeanVectorIdentities
open scoped Topology ContDiff

private theorem mean_slice_smooth {g : VelocityField} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    ContDiff ℝ ∞ (meanVel (fun y => g (t, y))) := by
  change ContDiff ℝ ∞ (fun y : Space => meanVelocity g (t, y))
  have hm : ContDiff ℝ ∞ (meanVelocity g) := meanVelocity_contDiff (n := ⊤) hg
  exact hm.comp (f := fun y : Space => (t, y)) (contDiff_const.prodMk contDiff_id)

private theorem exists_extension {u : VelocityField} {a b r t R : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r) :
    let V := meanVel (fun y => u (t, y))
    ∃ O : Set Space, IsOpen O ∧ closedBall (0 : Space) R ⊆ O ∧ O ⊆ ball (0 : Space) r ∧
      MapsTo reflect O O ∧ ∃ E : Space → Space, ContDiff ℝ ∞ E ∧ EqOn V E O ∧
        EqOn (meridional V) (meridional E) O := by
  let V := meanVel (fun y => u (t, y))
  change ∃ O : Set Space, IsOpen O ∧ closedBall (0 : Space) R ⊆ O ∧ O ⊆ ball (0 : Space) r ∧
    MapsTo reflect O O ∧ ∃ E : Space → Space, ContDiff ℝ ∞ E ∧ EqOn V E O ∧
      EqOn (meridional V) (meridional E) O
  let α := (a + t) / 2
  let β := (t + b) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hab : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hta : α ≤ t := by dsimp [α]; linarith [ht.1]
  have htb : t ≤ β := by dsimp [β]; linarith [ht.2]
  obtain ⟨Q, ho, hi, hs, hr, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension (⊤ : ℕ∞) hu ha hab hb hR hRr
  let B : Set Space := {x | (t, x) ∈ Q}
  let O : Set Space := B ∩ reflect ⁻¹' B
  let E := meanVel (fun y => g (t, y))
  have hB : IsOpen B := ho.preimage (continuous_const.prodMk continuous_id)
  have hO : IsOpen O := hB.inter (hB.preimage reflectCLM.continuous)
  have hinner : closedBall (0 : Space) R ⊆ O := by
    intro x hx
    have hxR : reflect x ∈ closedBall (0 : Space) R := by
      simpa only [mem_closedBall_zero_iff, norm_reflect] using hx
    exact ⟨hi ⟨⟨hta, htb⟩, hx⟩, hi ⟨⟨hta, htb⟩, hxR⟩⟩
  have hsym : MapsTo reflect O O := by
    intro x hx
    refine ⟨hx.2, ?_⟩
    change reflect (reflect x) ∈ B
    rw [reflect_reflect]
    exact hx.1
  have hmean : EqOn (meanVelocity u) (meanVelocity g) Q := meanVelocity_eqOn hr hug
  have heq : EqOn V E B := by
    intro x hx
    change meanVelocity u (t, x) = meanVelocity g (t, x)
    exact hmean hx
  have hE : ContDiff ℝ ∞ E := mean_slice_smooth hg t
  refine ⟨O, hO, hinner, (fun x hx => (hs hx.1).2), hsym, E, hE, ?_, ?_⟩
  · intro x hx
    exact heq hx.1
  · intro x hx
    simp only [meridional, reflected, heq hx.1, heq hx.2]

private theorem germ {O : Set Space} {V E : Space → Space}
    (hO : IsOpen O) (he : EqOn V E O) {x : Space} (hx : x ∈ O) : V =ᶠ[𝓝 x] E :=
  Filter.mem_of_superset (hO.mem_nhds hx) (fun _ h => he h)

private theorem curl_germ {U V : Space → Space} {x : Space} (h : U =ᶠ[𝓝 x] V) :
    curlField U =ᶠ[𝓝 x] curlField V := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [← curlLinear_fderiv, ← curlLinear_fderiv, hy]

private theorem derivativeSq_germ {U V : Space → Space} {x : Space} (h : U =ᶠ[𝓝 x] V) :
    derivativeSq U x = derivativeSq V x := by simp only [derivativeSq, h.fderiv_eq]

private theorem hessianSq_germ {U V : Space → Space} {x : Space} (h : U =ᶠ[𝓝 x] V) :
    hessianSq U x = hessianSq V x := by
  apply Finset.sum_congr rfl
  intro i _
  apply derivativeSq_germ
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  exact congrArg (fun A : Space →L[ℝ] Space => A (EuclideanSpace.single i 1)) hy

private theorem integral_congr_support {χ Z f g : Space → ℝ}
    (hZ : ∀ x ∉ tsupport χ, Z x = 0) (he : ∀ x ∈ tsupport χ, f x = g x) :
    (∫ x, Z x * f x) = ∫ x, Z x * g x := by
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ tsupport χ
  · rw [he x hx]
  · rw [hZ x hx, zero_mul, zero_mul]

private theorem cutoff_sq_zero {χ : Space → ℝ} {x : Space} (hx : x ∉ tsupport χ) :
    χ x ^ 2 = 0 := by rw [image_eq_zero_of_notMem_tsupport hx]; norm_num

private theorem cutoff_gradient_sq_zero {χ : Space → ℝ} {x : Space} (hx : x ∉ tsupport χ) :
    ‖gradient χ x‖ ^ 2 = 0 := by
  have he : gradient χ x = 0 := by
    ext i
    rw [EulerMeanHarmonic.gradient_coordinate]
    unfold EulerVectorCalculus.partialDerivative
    rw [fderiv_of_notMem_tsupport ℝ hx]
    simp
  rw [he, norm_zero, zero_pow (by norm_num)]

/-- Coefficient-one contractions for the meridional component of the
original local fluid's own angular mean. -/
theorem vorticity_contractions_on_cylinder {u : VelocityField} {a b r t R : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    {χ : Space → ℝ} (hχ : Continuous χ) (hχrot : ∀ θ x, χ (rot θ x) = χ x)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R) :
    let V := meanVel (fun y => u (t, y))
    vorticityEnergy χ (meridional V) ≤ vorticityEnergy χ V ∧
      vorticityGradientEnergy χ (meridional V) ≤ vorticityGradientEnergy χ V := by
  let V := meanVel (fun y => u (t, y))
  change vorticityEnergy χ (meridional V) ≤ vorticityEnergy χ V ∧
    vorticityGradientEnergy χ (meridional V) ≤ vorticityGradientEnergy χ V
  obtain ⟨O, ho, hi, _, _, E, hE, hVE, hBE⟩ := exists_extension hu ht hR hRr
  have hjV (x : Space) (hx : x ∈ tsupport χ) := germ ho hVE (hi (hsχ hx))
  have hjB (x : Space) (hx : x ∈ tsupport χ) := germ ho hBE (hi (hsχ hx))
  rw [vorticityEnergy_congr hjB, vorticityEnergy_congr hjV,
    vorticityGradientEnergy_congr hjB, vorticityGradientEnergy_congr hjV]
  have hh := meridional_vorticity_contractions (hE.of_le (by simp)) hχ
    (cutoff_reflect hχrot) R
  simpa only [weighted_setIntegral_eq hsχ, vorticityEnergy, vorticityGradientEnergy] using hh

/-- The actual meridional derivative and Hessian are paid by the
original mean's vorticity energies. Both cutoff costs remain literal. -/
theorem recovery_on_cylinder {u : VelocityField} {a b r t R : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    (hdiv : ∀ x ∈ ball (0 : Space) r, spatialDivergence u t x = 0)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχrot : ∀ θ x, χ (rot θ x) = χ x)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R) :
    let V := meanVel (fun y => u (t, y))
    let B := meridional V
    (∫ x, χ x ^ 2 * derivativeSq B x) ≤
      4 * vorticityEnergy χ V + 8 * cutoffVelocityEnergy χ B ∧
    (∫ x, χ x ^ 2 * hessianSq B x) ≤
      4 * vorticityGradientEnergy χ V + 8 * cutoffDerivativeEnergy χ B := by
  let V := meanVel (fun y => u (t, y))
  let B := meridional V
  obtain ⟨O, ho, hi, hs, hr, E, hE, hVE, hBE⟩ := exists_extension hu ht hR hRr
  let D := meridional E
  have hD : ContDiff ℝ ∞ D := meridional_contDiff (n := ⊤) hE
  have hjV (x : Space) (hx : x ∈ O) : V =ᶠ[𝓝 x] E := germ ho hVE hx
  have hjB (x : Space) (hx : x ∈ O) : B =ᶠ[𝓝 x] D := germ ho hBE hx
  have hEdiv (x : Space) (hx : x ∈ O) : divergence E x = 0 := by
    rw [divergence_eq_coordinate_sum, ← (hjV x hx).fderiv_eq]
    change spatialDivergence (meanVelocity u) t x = 0
    exact mean_incompressible_on_cylinder (hu.of_le (by simp)) ht
      (mem_ball_zero_iff.mp (hs hx)) hdiv
  have hDdiv (x : Space) (hx : x ∈ O) : divergence D x = 0 := by
    rw [divergence_meridional (hE.of_le (by simp)), hEdiv x hx, hEdiv _ (hr hx)]
    norm_num
  have hχO : tsupport χ ⊆ O := fun x hx => hi (hsχ hx)
  have hcχ : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Space) R).of_isClosed_subset (isClosed_tsupport _) hsχ
  have hd := weighted_derivativeSq_le χ D hχ hcχ hD (fun x hx => hDdiv x (hχO hx))
  have hh := weighted_hessianSq_le χ D hχ hcχ hD ho hχO hDdiv
  have h0 := integral_congr_support (fun x hx => cutoff_sq_zero hx)
    (fun x hx => derivativeSq_germ (hjB x (hχO hx)))
  have h1 := integral_congr_support (fun x hx => cutoff_sq_zero hx)
    (fun x hx => hessianSq_germ (hjB x (hχO hx)))
  have h2 := integral_congr_support (fun x hx => cutoff_gradient_sq_zero hx)
    (fun x hx => congrArg (fun z : Space => ‖z‖ ^ 2) ((hjB x (hχO hx)).eq_of_nhds))
  have h3 := integral_congr_support (fun x hx => cutoff_gradient_sq_zero hx)
    (fun x hx => derivativeSq_germ (hjB x (hχO hx)))
  have hY : vorticityEnergy χ B = vorticityEnergy χ D :=
    vorticityEnergy_congr (fun x hx => hjB x (hχO hx))
  have hM : vorticityGradientEnergy χ B = vorticityGradientEnergy χ D :=
    vorticityGradientEnergy_congr (fun x hx => hjB x (hχO hx))
  have hp := vorticity_contractions_on_cylinder hu ht hR hRr hχ.continuous hχrot hsχ
  change vorticityEnergy χ B ≤ vorticityEnergy χ V ∧
    vorticityGradientEnergy χ B ≤ vorticityGradientEnergy χ V at hp
  change (∫ x, χ x ^ 2 * derivativeSq B x) ≤ _ ∧
    (∫ x, χ x ^ 2 * hessianSq B x) ≤ _
  change _ ≤ 4 * vorticityEnergy χ D + 8 * _ at hd
  change _ ≤ 4 * vorticityGradientEnergy χ D + 8 * _ at hh
  change (∫ x, ‖gradient χ x‖ ^ 2 * ‖B x‖ ^ 2) = cutoffVelocityEnergy χ D at h2
  change (∫ x, ‖gradient χ x‖ ^ 2 * derivativeSq B x) = cutoffDerivativeEnergy χ D at h3
  rw [h0, h1]
  simp only [cutoffVelocityEnergy, cutoffDerivativeEnergy] at h2 h3 ⊢
  rw [h2, h3]
  rw [hY, hM] at hp
  constructor <;> linarith [hp.1, hp.2]

end Mettapedia.FluidDynamics.NavierStokes.CIVLocalMeridional
