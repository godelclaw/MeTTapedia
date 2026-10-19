import MettapediaNS.CIVLocalMeanSwirlEquation
import MettapediaNS.CIVAngularCurl
import MettapediaNS.WholeSpaceBKM
import Euler.CurlTimeDerivative
import Euler.CurlTransportAlgebra
import NavierStokes.ComparatorBridge

/-!
# The original local unforced fluid's actual vorticity equation

Mixed differentiation and curl remove pressure from the actual momentum
equation. A smooth pressure for the same local velocity extension is
used only for that calculation. The original pressure needs spatial C1
on the observed slice; no terminal pressure estimate is inferred.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVLocalVorticityEquation

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
  (VelocityField PressureField temporalDerivative spatialDerivative spatialDivergence
    navierStokesResidual advection coordinateVector)
open SwirlBudget CIVAngularCurl CIVAngularEquation CIVAngularLocal CIVPressureGauge CIVOriginalRescaling
open EulerSmoothLimit EulerVectorCalculus EulerMeanVectorIdentities EulerMeanHarmonic EulerMeanCutoffCurl
open scoped Topology ContDiff Laplacian

/-- The curl of the same instantaneous original velocity. -/
def curlVelocity (u : VelocityField) : VelocityField := fun q =>
  curlField (fun y => u (q.1, y)) q.2

theorem curlVelocity_smooth {u : VelocityField} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (curlVelocity u) := by
  have he : curlVelocity u = fun q =>
      curlLinear ((fderiv ℝ u q).comp (ContinuousLinearMap.inr ℝ ℝ Space)) := by
    funext q
    rw [← Euler.ComparatorBridge.fderiv_spatial_slice (hu.differentiable (by simp) q),
      curlLinear_fderiv]
    rfl
  rw [he]
  exact curlLinear.contDiff.comp ((hu.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)

private theorem curl_congr {U V : Space → Space} {x : Space} (h : U =ᶠ[𝓝 x] V) :
    curlField U x = curlField V x := by
  rw [← curlLinear_fderiv, ← curlLinear_fderiv, h.fderiv_eq]

/-- A local momentum germ, rather than an independent vorticity
equation, supplies the full viscous vorticity evolution. -/
theorem vorticity_equation_at {u : VelocityField} {p : PressureField} {t : ℝ} {x : Space}
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ (fun y => p (t, y)))
    (heq : ∀ᶠ y in 𝓝 x, navierStokesResidual u p t y = 0)
    (hdiv : spatialDivergence u t x = 0) :
    HasDerivAt (fun s => curlVelocity u (s, x))
      (Δ (fun y => curlVelocity u (t, y)) x +
        fderiv ℝ (fun y => u (t, y)) x (curlVelocity u (t, x)) -
        fderiv ℝ (fun y => curlVelocity u (t, y)) x (u (t, x))) t := by
  let U := fun y => u (t, y)
  let P := fun y => p (t, y)
  let B := fun y => -fderiv ℝ U y (U y) - gradient P y
  have hU : ContDiff ℝ ∞ U := hu.comp (contDiff_const.prodMk contDiff_id)
  have hB : ContDiff ℝ ∞ B :=
    ((hU.fderiv_right (m := ∞) (by simp)).clm_apply hU).neg.sub
      (EulerMeanSolenoidal.contDiff_gradient hp)
  have hL : ContDiff ℝ ∞ (Δ U) := vector_laplacian_smooth U hU
  have hspatial := Euler.ComparatorBridge.spatial_fderiv_hasDerivAt
    (u := u) (t := t) (x := x) ((hu.of_le (by simp)).contDiffAt (x := (t, x)))
  have ht := curlLinear.hasFDerivAt.comp_hasDerivAt t hspatial
  simp only [Function.comp_def, curlLinear_fderiv] at ht
  change HasDerivAt (fun s => curlVelocity u (s, x))
    (curlField (fun y => temporalDerivative u t y) x) t at ht
  have hT : (fun y => temporalDerivative u t y) =ᶠ[𝓝 x] fun y => Δ U y + B y := by
    filter_upwards [heq] with y hy
    rw [navierStokesResidual, advection, spatialDerivative,
      _root_.NavierStokes.ComparatorBridge.laplacian_eq u t y (hU.of_le (by simp)),
      _root_.NavierStokes.ComparatorBridge.gradient_eq] at hy
    apply eq_of_sub_eq_zero
    convert! hy using 1
    dsimp only [U, B, P]
    abel
  have hcurlT := curl_congr hT
  have hsplit : curlField (fun y => Δ U y + B y) x = curlField (Δ U) x + curlField B x := by
    rw [← curlLinear_fderiv, fderiv_fun_add (hL.differentiable (by simp) x)
      (hB.differentiable (by simp) x), map_add, curlLinear_fderiv, curlLinear_fderiv]
  have hc : curlField U = vectorCurl U := funext fun y =>
    WholeSpaceBKM.curlField_eq_vectorCurl (hU.differentiable (by simp) y)
  have hcurlL : curlField (Δ U) x = Δ (curlField U) x := by
    rw [WholeSpaceBKM.curlField_eq_vectorCurl (hL.differentiable (by simp) x), hc,
      laplacian_vectorCurl U hU]
  have hdu : divergence U x = 0 := by
    rw [divergence_eq_coordinate_sum]
    simpa only [U, spatialDivergence, spatialDerivative, coordinateVector] using hdiv
  have hcurlB := EulerComparatorCurlTransport.vectorCurl_euler_rhs U P hU hp x hdu
  rw [← hc] at hcurlB
  have hrhs : curlField B x = fderiv ℝ U x (curlField U x) -
      fderiv ℝ (curlField U) x (U x) := by
    rw [WholeSpaceBKM.curlField_eq_vectorCurl (hB.differentiable (by simp) x)]
    exact hcurlB
  rw [hcurlT, hsplit, hcurlL, hrhs] at ht
  simpa only [U, curlVelocity, add_sub_assoc] using ht

/-- A common open velocity neighbourhood preserves the actual joint
curl field, including its spatial and time germs. -/
theorem curlVelocity_eqOn {u g : VelocityField} {O : Set (ℝ × Space)}
    (ho : IsOpen O) (hug : EqOn u g O) : EqOn (curlVelocity u) (curlVelocity g) O := by
  intro q hq
  have hs : (fun y => u (q.1, y)) =ᶠ[𝓝 q.2] fun y => g (q.1, y) :=
    Filter.mem_of_superset
      ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (ho.mem_nhds hq))
      (fun _ h => hug h)
  exact curl_congr hs

/-- The original local unforced fluid needs only the stated local
velocity smoothness and spatial C1 pressure. All terms are its own curl,
transport, stretching and complete three-dimensional Laplacian. -/
theorem original_vorticity_equation {u : VelocityField} {p : PressureField}
    {a b r t : ℝ} {x : Space}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (hp : ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (ht : t ∈ Ioo a b) (hx : ‖x‖ < r)
    (heq : ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0)
    (hdiv : spatialDivergence u t x = 0) :
    HasDerivAt (fun s => curlVelocity u (s, x))
      (Δ (fun y => curlVelocity u (t, y)) x +
        fderiv ℝ (fun y => u (t, y)) x (curlVelocity u (t, x)) -
        fderiv ℝ (fun y => curlVelocity u (t, y)) x (u (t, x))) t := by
  let α := (a + t) / 2
  let β := (t + b) / 2
  let ρ := (‖x‖ + r) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hab : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hαt : α < t := by dsimp [α]; linarith [ht.1]
  have htβ : t < β := by dsimp [β]; linarith [ht.2]
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg x]
  have hρr : ρ < r := by dsimp [ρ]; linarith
  have hxρ : ‖x‖ < ρ := by dsimp [ρ]; linarith
  obtain ⟨O, ho, hi, _, _, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension (⊤ : ℕ∞) hu ha hab hb hρ hρr
  have hO (y : Space) (hy : y ∈ ball (0 : Space) ρ) : (t, y) ∈ O :=
    hi ⟨⟨hαt.le, htβ.le⟩, ball_subset_closedBall hy⟩
  have hjet (y : Space) (hy : y ∈ ball (0 : Space) ρ) : u =ᶠ[𝓝 (t, y)] g :=
    Filter.mem_of_superset (ho.mem_nhds (hO y hy)) (fun _ h => hug h)
  have hlocal : ∀ y ∈ ball (0 : Space) ρ, navierStokesResidual g p t y = 0 := by
    intro y hy
    rw [← residual_congr_of_eventuallyEq (hjet y hy) Filter.EventuallyEq.rfl]
    exact heq y (ball_subset_ball hρr.le hy)
  have hcanon := fun y hy => canonicalPressure_momentum hg
    (hp.mono (ball_subset_ball hρr.le)) hlocal (x := y) hy
  have hxball : x ∈ ball (0 : Space) ρ := mem_ball_zero_iff.mpr hxρ
  have hdivg : spatialDivergence g t x = 0 := by
    rw [← divergence_congr_of_eventuallyEq (hjet x hxball)]
    exact hdiv
  have he : ∀ᶠ y in 𝓝 x, navierStokesResidual g (canonicalPressure g) t y = 0 :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hxball) (fun y hy => hcanon y hy)
  have hcalc := vorticity_equation_at hg
    ((canonicalPressure_smooth hg).comp (contDiff_const.prodMk contDiff_id)) he hdivg
  have hω : curlVelocity u =ᶠ[𝓝 (t, x)] curlVelocity g :=
    Filter.mem_of_superset (ho.mem_nhds (hO x hxball)) (fun _ h => curlVelocity_eqOn ho hug h)
  have hωx : (fun y => curlVelocity u (t, y)) =ᶠ[𝓝 x] fun y => curlVelocity g (t, y) :=
    hω.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have hux : (fun y => u (t, y)) =ᶠ[𝓝 x] fun y => g (t, y) :=
    (hjet x hxball).comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have hωt : (fun s => curlVelocity u (s, x)) =ᶠ[𝓝 t] fun s => curlVelocity g (s, x) :=
    hω.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hLap : Δ (fun y => curlVelocity u (t, y)) x = Δ (fun y => curlVelocity g (t, y)) x :=
    (InnerProductSpace.laplacian_congr_nhds hωx).eq_of_nhds
  rw [hωx.fderiv_eq, hux.fderiv_eq, hωx.eq_of_nhds, hux.eq_of_nhds, hLap]
  exact hcalc.congr_of_eventuallyEq hωt

end Mettapedia.FluidDynamics.NavierStokes.CIVLocalVorticityEquation
