import MettapediaNS.CIVPrelimitObservations
import MettapediaNS.CIVMollifier

/-!
# Time equicontinuity from the complete prelimit equation

Fixed-radius spatial observations have uniformly bounded time rates.
Spatial Lipschitz control then recovers the original scalar, with an
error tending to zero with the radius. This implements the time
compactness input in CIV, Section 4, using actual mollifiers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitContinuity

open MeasureTheory Set Function Filter Metric
open CIVPartialDiffusion CIVPotentialLift CIVPotentialRescaling CIVLiftedWeakEquation
open CIVObservationCost CIVPrelimitObservations CIVMollifier
open _root_.NavierStokes.AxisymmetricFields (Profile)
open scoped Topology ContDiff NNReal

private theorem directional_translate (ψ : LiftSpace → ℝ) (x v : LiftSpace) :
    directional v (fun y => ψ (y - x)) = fun y => directional v ψ (y - x) := by
  funext y
  exact congrArg (fun f : LiftSpace →L[ℝ] ℝ => f v) (fderiv_comp_sub x)

private theorem laplacian_translate (ψ : LiftSpace → ℝ) (x : LiftSpace) :
    partialLaplacian radialDirection (fun y => ψ (y - x)) =
      fun y => partialLaplacian radialDirection ψ (y - x) := by
  funext y
  simp only [partialLaplacian, directional_translate]

/-- Moving a spatial observation does not change its cost under Haar
measure. The field bounds remain local to the translated support. -/
theorem observationCost_translate {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    (ψ : LiftSpace → ℝ) (M L D A S G : ℝ≥0) (x : LiftSpace) :
    observationCost μ (fun y => ψ (y - x)) M L D A S G =
      observationCost μ ψ M L D A S G := by
  unfold observationCost
  have he (y : LiftSpace) : rateDensity (fun y => ψ (y - x)) M L D A S G y =
      rateDensity ψ M L D A S G (y - x) := by
    simp only [rateDensity, fderiv_comp_sub, directional_translate, laplacian_translate]
  simp_rw [he]
  exact integral_sub_right_eq_self _ x

/-- A nonnegative unit-mass observation retains a local pointwise error. -/
theorem average_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {ψ q : E → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hq : Continuous q) (hn : ∀ y, 0 ≤ ψ y) (h1 : (∫ y, ψ y ∂μ) = 1)
    {a e : ℝ} (hb : ∀ y ∈ tsupport ψ, |q y - a| ≤ e) :
    |(∫ y, ψ y * q y ∂μ) - a| ≤ e := by
  have hi := hψ.integrable_of_hasCompactSupport hc (μ := μ)
  have hiq : Integrable (fun y => ψ y * q y) μ :=
    (hψ.mul hq).integrable_of_hasCompactSupport hc.mul_right
  have hid : (∫ y, ψ y * q y ∂μ) - a = ∫ y, ψ y * (q y - a) ∂μ := by
    simp_rw [mul_sub]
    rw [integral_sub hiq (hi.mul_const a), integral_mul_const, h1, one_mul]
  rw [hid]
  calc
    _ ≤ ∫ y, |ψ y * (q y - a)| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := μ) (fun y => ψ y * (q y - a))
    _ ≤ ∫ y, e * ψ y ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (hi.const_mul e)
      filter_upwards [] with y
      by_cases hy : y ∈ tsupport ψ
      · rw [abs_mul, abs_of_nonneg (hn y), mul_comm e]
        exact mul_le_mul_of_nonneg_left (hb y hy) (hn y)
      · simp [image_eq_zero_of_notMem_tsupport hy]
    _ = e := by rw [integral_const_mul, h1, mul_one]

/-- A normalized observation supported in a ball controls the original
scalar's time increments. The two spatial errors and the full PDE rate
are retained separately. -/
theorem lifted_time_increment {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    {B F U Q : Profile} {ψ : LiftSpace → ℝ} {J : Set ℝ}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hQ : ContDiff ℝ ∞ Q)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hn : ∀ y, 0 ≤ ψ y) (h1 : (∫ y, ψ y ∂μ) = 1)
    (hJ : Convex ℝ J) (δ : ℝ) (M L D A S G Lq : ℝ≥0) (hδ : δ ^ 2 ≤ A)
    (x : LiftSpace) {r : ℝ} (hr : 0 ≤ r) (hsupp : tsupport ψ ⊆ closedBall x r)
    (hlip : ∀ t ∈ J, LipschitzOnWith Lq (lift Q t) (closedBall x r))
    (hq : ∀ t ∈ J, ∀ y ∈ tsupport ψ, |lift Q t y| ≤ M)
    (hb : ∀ t ∈ J, ∀ y ∈ tsupport ψ, ‖drift B U t y‖ ≤ L)
    (hd : ∀ t ∈ J, ∀ y ∈ tsupport ψ, |liftedDivergence B U t y| ≤ D)
    (hH : ∀ t ∈ J, ∀ y ∈ tsupport ψ, |(lift F t y) ^ 2| ≤ S)
    (hR : ∀ t ∈ J, ∀ y ∈ tsupport ψ,
      |lift (anisotropicResidual δ B F U Q) t y| ≤ G)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    |lift Q t x - lift Q s x| ≤
      2 * Lq * r + observationCost μ ψ M L D A S G * |t - s| := by
  have herr (a : ℝ) (ha : a ∈ J) :
      |(∫ y, ψ y * lift Q a y ∂μ) - lift Q a x| ≤ Lq * r := by
    apply average_error hψ.continuous hc (lift_slice_smooth hQ a).continuous hn h1
    intro y hy
    have hp := (hlip a ha).dist_le_mul y (hsupp hy) x (mem_closedBall_self hr)
    calc
      _ ≤ Lq * dist y x := by simpa only [Real.dist_eq] using hp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsupp hy) Lq.coe_nonneg
  have ht' := herr t ht
  rw [abs_sub_comm] at ht'
  have hs' := herr s hs
  have hi := lifted_observation_increment (μ := μ) hB hF hU hQ hψ hc hJ δ M L D A S G hδ
    hq hb hd hH hR hs ht
  calc
    _ ≤ |lift Q t x - (∫ y, ψ y * lift Q t y ∂μ)| +
        |(∫ y, ψ y * lift Q t y ∂μ) - lift Q s x| := abs_sub_le _ _ _
    _ ≤ |lift Q t x - (∫ y, ψ y * lift Q t y ∂μ)| +
        (|(∫ y, ψ y * lift Q t y ∂μ) - (∫ y, ψ y * lift Q s y ∂μ)| +
         |(∫ y, ψ y * lift Q s y ∂μ) - lift Q s x|) :=
      add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ Lq * r + (observationCost μ ψ M L D A S G * |t - s| + Lq * r) :=
      add_le_add ht' (add_le_add hi hs')
    _ = _ := by ring

/-- The support of the genuine translated normalized mollifier. -/
theorem translated_kernel_support {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    (r : ℝ) (hr : 0 < r) (x : LiftSpace) :
    tsupport (fun y => kernel μ r hr (y - x)) ⊆ closedBall x (2 * r) := by
  intro y hy
  have h := tsupport_comp_subset_preimage (kernel μ r hr)
    (continuous_id.sub continuous_const) hy
  rw [kernel_tsupport] at h
  change dist (y - x) 0 ≤ 2 * r at h
  simpa only [mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero] using h

/-- The complete lifted equations and the stated local spatial bounds
give one time modulus for an entire family. The margin keeps every
mollifier inside the region where the bounds hold. -/
theorem uniform_time_equicontinuity {ι : Type*}
    {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    {B F U Q : ι → Profile} {δ : ι → ℝ} {J : Set ℝ} {K W : Set LiftSpace}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hU : ∀ i, ContDiff ℝ ∞ (U i)) (hQ : ∀ i, ContDiff ℝ ∞ (Q i))
    (hJ : Convex ℝ J) (M L D A S G Lq : ℝ≥0)
    (hδ : ∀ i, δ i ^ 2 ≤ A)
    (hlip : ∀ i t, t ∈ J → LipschitzOnWith Lq (lift (Q i) t) W)
    (hq : ∀ i t, t ∈ J → ∀ y ∈ W, |lift (Q i) t y| ≤ M)
    (hb : ∀ i t, t ∈ J → ∀ y ∈ W, ‖drift (B i) (U i) t y‖ ≤ L)
    (hd : ∀ i t, t ∈ J → ∀ y ∈ W, |liftedDivergence (B i) (U i) t y| ≤ D)
    (hH : ∀ i t, t ∈ J → ∀ y ∈ W, |(lift (F i) t y) ^ 2| ≤ S)
    (hR : ∀ i t, t ∈ J → ∀ y ∈ W,
      |lift (anisotropicResidual (δ i) (B i) (F i) (U i) (Q i)) t y| ≤ G)
    {ρ : ℝ} (hρ : 0 < ρ) (hmargin : ∀ x ∈ K, closedBall x ρ ⊆ W) :
    ∀ ε > 0, ∃ γ > 0, ∀ i s, s ∈ J → ∀ t, t ∈ J → ∀ x ∈ K,
      |t - s| < γ → |lift (Q i) t x - lift (Q i) s x| < ε := by
  intro ε hε
  let r := min (ρ / 4) (ε / (16 * ((Lq : ℝ) + 1)))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrρ : 2 * r ≤ ρ := by
    have h := min_le_left (ρ / 4) (ε / (16 * ((Lq : ℝ) + 1)))
    change r ≤ ρ / 4 at h
    linarith
  have hre : 4 * (Lq : ℝ) * r ≤ ε / 4 := by
    have h := min_le_right (ρ / 4) (ε / (16 * ((Lq : ℝ) + 1)))
    change r ≤ ε / (16 * ((Lq : ℝ) + 1)) at h
    have hp := (le_div_iff₀ (by positivity : 0 < 16 * ((Lq : ℝ) + 1))).mp h
    nlinarith [Lq.coe_nonneg]
  let C := observationCost μ (kernel μ r hr) M L D A S G
  have hC : 0 ≤ C := observationCost_nonneg μ _ M L D A S G
  refine ⟨ε / (2 * (C + 1)), by positivity, ?_⟩
  intro i s hs t ht x hx hst
  let ψ : LiftSpace → ℝ := fun y => kernel μ r hr (y - x)
  have hψ : ContDiff ℝ ∞ ψ := (kernel_smooth r hr).comp (contDiff_id.sub contDiff_const)
  have hc : HasCompactSupport ψ :=
    (bump r hr).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subRight x)
  have hsup : tsupport ψ ⊆ closedBall x (2 * r) := translated_kernel_support r hr x
  have hball : closedBall x (2 * r) ⊆ W := (closedBall_subset_closedBall hrρ).trans (hmargin x hx)
  have hsupW := hsup.trans hball
  have hint : (∫ y, ψ y ∂μ) = 1 := by
    change (∫ y, kernel μ r hr (y - x) ∂μ) = 1
    rw [integral_sub_right_eq_self, kernel_integral]
  have hi := lifted_time_increment (hB i) (hF i) (hU i) (hQ i) hψ hc
    (fun y => kernel_nonneg r hr (y - x)) hint hJ (δ i) M L D A S G Lq (hδ i) x
    (by positivity : 0 ≤ 2 * r) hsup
    (fun a ha => (hlip i a ha).mono hball)
    (fun a ha y hy => hq i a ha y (hsupW hy))
    (fun a ha y hy => hb i a ha y (hsupW hy))
    (fun a ha y hy => hd i a ha y (hsupW hy))
    (fun a ha y hy => hH i a ha y (hsupW hy))
    (fun a ha y hy => hR i a ha y (hsupW hy)) hs ht
  rw [show observationCost μ ψ M L D A S G = C from observationCost_translate _ _ _ _ _ _ _ x] at hi
  have hp := (lt_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hst
  nlinarith [abs_nonneg (t - s)]

open CIVAxisymmetricVorticity
open _root_.NavierStokes.AxisymmetricResidual hiding lift
open _root_.NavierStokes.ProblemStatement

/-- Actual unforced Cartesian equations at the sampled times remove the
residual in the preceding uniform modulus. The scalar is the rescaled
potential vorticity of that same velocity. Viscosity one, smooth global
profile extensions and the local CIV bounds remain explicit hypotheses. -/
theorem rescaled_unforced_time_equicontinuity {ι : Type*}
    {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    {B F U P : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P)
    (ℓ δ c : ι → ℝ) (hδ0 : ∀ i, δ i ≠ 0) {J : Set ℝ} (hJ : Convex ℝ J)
    (hdiv : ∀ i t, t ∈ J → ∀ x, spatialDivergence (velocity B F U) (ℓ i ^ 2 * t) x = 0)
    (heq : ∀ i t, t ∈ J → ∀ x,
      navierStokesResidual (velocity B F U) (pressure P) (ℓ i ^ 2 * t) x = 0)
    {K W : Set LiftSpace} {ρ : ℝ} (hρ : 0 < ρ)
    (hmargin : ∀ x ∈ K, closedBall x ρ ⊆ W) :
    let Bs := fun i => scaledProfile (ℓ i) (δ i) (c i) (ℓ i ^ 2) B
    let Fs := fun i => scaledProfile (ℓ i) (δ i) (c i) (ℓ i ^ 2 * δ i) F
    let Us := fun i => scaledProfile (ℓ i) (δ i) (c i) (ℓ i * δ i) U
    let Qs := fun i => scaledProfile (ℓ i) (δ i) (c i) (ℓ i ^ 3 * δ i) (potentialVorticity B U)
    ∀ M L D A S Lq : ℝ≥0,
      (∀ i, δ i ^ 2 ≤ A) →
      (∀ i t, t ∈ J → LipschitzOnWith Lq (lift (Qs i) t) W) →
      (∀ i t, t ∈ J → ∀ y ∈ W, |lift (Qs i) t y| ≤ M) →
      (∀ i t, t ∈ J → ∀ y ∈ W, ‖drift (Bs i) (Us i) t y‖ ≤ L) →
      (∀ i t, t ∈ J → ∀ y ∈ W, |liftedDivergence (Bs i) (Us i) t y| ≤ D) →
      (∀ i t, t ∈ J → ∀ y ∈ W, |(lift (Fs i) t y) ^ 2| ≤ S) →
      ∀ ε > 0, ∃ γ > 0, ∀ i s, s ∈ J → ∀ t, t ∈ J → ∀ x ∈ K,
        |t - s| < γ → |lift (Qs i) t x - lift (Qs i) s x| < ε := by
  dsimp only
  intro M L D A S Lq hδ hlip hq hb hd hH
  have hQ : ContDiff ℝ ∞ (potentialVorticity B U) :=
    (directional_smooth hB (0, (0, 1))).neg.sub (directional_smooth hU (0, (1, 0)))
  apply uniform_time_equicontinuity (μ := μ)
    (fun i => scaledProfile_smooth hB (ℓ i) (δ i) (c i) _)
    (fun i => scaledProfile_smooth hF (ℓ i) (δ i) (c i) _)
    (fun i => scaledProfile_smooth hU (ℓ i) (δ i) (c i) _)
    (fun i => scaledProfile_smooth hQ (ℓ i) (δ i) (c i) _)
    hJ M L D A S 0 Lq hδ hlip hq hb hd hH _ hρ hmargin
  intro i t ht y _
  have hz := rescaled_unforced_equation hB hF hU hP (ℓ i) (δ i) (c i) t
    (radialEnergy y.1) y.2 (hδ0 i) (div_nonneg (sq_nonneg _) (by norm_num))
    (hdiv i t ht) (heq i t ht)
  change |anisotropicResidual _ _ _ _ _ (t, (radialEnergy y.1, y.2))| ≤ (0 : ℝ)
  rw [hz, abs_zero]

end Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitContinuity
