import MettapediaNS.CIVMeanSwirlEquation
import MettapediaNS.CIVAngularSmooth

/-!
# Swirl of the original local unforced fluid's own angular mean

The actual local momentum equation constructs the scalar swirl source.
Pressure needs only spatial C1 regularity at the observed time. A
constructed smooth pressure is used solely for the local momentum
identity; no terminal pressure-integrability transfer is asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVLocalMeanSwirlEquation

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularEquation CIVAngularLocal CIVAngularSmooth
open CIVCirculation CIVActualCirculation CIVMeanSwirlEquation CIVComponentRescaling CIVMeridianProfiles
open CIVPrelimitExtensions CIVPressureGauge CIVOriginalRescaling
open scoped Topology ContDiff

private theorem component_germ {u v : VelocityField} {t : ℝ} {x : Plane}
    (h : u =ᶠ[𝓝 (t, meridian x)] v) (i : Fin 3) :
    component u i =ᶠ[𝓝 (t, x)] component v i := by
  have ht : Tendsto meridianPoint (𝓝 (t, x)) (𝓝 (t, meridian x)) :=
    meridianPoint_smooth.continuous.continuousAt.tendsto
  filter_upwards [h.comp_tendsto ht] with q hq
  exact congrArg (fun a : Space => a i) hq

/-- The complete original local mean swirl equation, with precisely
the internally generated fluctuation--fluctuation force. -/
theorem original_swirl_equation_on_cylinder {u : VelocityField} {p : PressureField}
    {a b r t : ℝ} {x : Plane}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (hp : ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (ht : t ∈ Ioo a b) (hx : ‖meridian x‖ < r) (hx0 : x.1 ≠ 0)
    (heq : ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0) :
    swirlOperator 1 (component (meanVelocity u) 0) (component (meanVelocity u) 2)
      (component (meanVelocity u) 1) t x = internalForce u (t, meridian x) 1 := by
  let α := (a + t) / 2
  let β := (t + b) / 2
  let ρ := (‖meridian x‖ + r) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hab : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hαt : α < t := by dsimp [α]; linarith [ht.1]
  have htβ : t < β := by dsimp [β]; linarith [ht.2]
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg (meridian x)]
  have hρr : ρ < r := by dsimp [ρ]; linarith
  have hxρ : ‖meridian x‖ < ρ := by dsimp [ρ]; linarith
  obtain ⟨Ω, ho, hi, _, hr, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension (⊤ : ℕ∞) hu ha hab hb hρ hρr
  have hΩ (y : Space) (hy : y ∈ ball (0 : Space) ρ) : (t, y) ∈ Ω :=
    hi ⟨⟨hαt.le, htβ.le⟩, ball_subset_closedBall hy⟩
  have hjet (y : Space) (hy : y ∈ ball (0 : Space) ρ) : u =ᶠ[𝓝 (t, y)] g :=
    Filter.mem_of_superset (ho.mem_nhds (hΩ y hy)) (fun _ h => hug h)
  have hlocal : ∀ y ∈ ball (0 : Space) ρ, navierStokesResidual g p t y = 0 := by
    intro y hy
    rw [← residual_congr_of_eventuallyEq (hjet y hy) Filter.EventuallyEq.rfl]
    exact heq y (ball_subset_ball hρr.le hy)
  have hpρ : ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) ρ) :=
    hp.mono (ball_subset_ball hρr.le)
  have hcanon : ∀ y ∈ ball (0 : Space) ρ,
      navierStokesResidual g (canonicalPressure g) t y = 0 :=
    fun y hy => canonicalPressure_momentum hg hpρ hlocal hy
  let E := meanVelocity g
  let P := meanPressure (canonicalPressure g)
  have hE : ContDiff ℝ ∞ E := meanVelocity_contDiff (n := ⊤) hg
  have hP : ContDiff ℝ ∞ P := meanPressure_smooth (canonicalPressure_smooth hg)
  have hgSlice : ContDiff ℝ ∞ (fun y : Space => g (t, y)) :=
    hg.comp (f := fun y : Space => (t, y)) (contDiff_const.prodMk contDiff_id)
  have hrot : AxisymmetricVelocity E t :=
    meanVel_rot (U := fun y : Space => g (t, y)) hgSlice.continuous
  have hpress : angularDerivative P t (meridian x) = 0 := by
    apply angularDerivative_eq_zero
      (fun θ y => meanPressure_rot (canonicalPressure_smooth hg).continuous t θ y)
    exact (hP.comp (f := fun y : Space => (t, y))
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) (meridian x)
  have hmean : navierStokesResidual E P t (meridian x) = internalForce g (t, meridian x) := by
    apply averaged_equation_of_unforced (hg.of_le (by simp))
      ((canonicalPressure_smooth hg).of_le (by simp))
    intro θ _
    exact hcanon _ (mem_ball_zero_iff.mpr (by simpa only [norm_rot] using hxρ))
  have hcalc := actual_swirl_equation hE hrot hpress hx0 hmean
  have hj := mean_force_germs_of_extension ho hr hug
    (hΩ (meridian x) (mem_ball_zero_iff.mpr hxρ))
  rw [swirlOperator_congr (component_germ hj.2.1 0) (component_germ hj.2.1 2)
    (component_germ hj.2.1 1), hj.2.2.eq_of_nhds]
  exact hcalc

private theorem abs_component_le (v : Space) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

/-- The original essential weighted C1 defect pays the actual swirl
source. Its norm remains the original spatial operator norm. -/
theorem original_swirl_source_bound {u : VelocityField} {p : PressureField}
    {a b r t ε : ℝ} {x : Plane}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (hp : ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (ht : t ∈ Ioo a b) (ht0 : t < 0) (hx : ‖meridian x‖ < r) (hx0 : x.1 ≠ 0)
    (heq : ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0)
    (hε : 0 ≤ ε)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder a b r), weightedDefect u z ≤ ε) :
    |swirlOperator 1 (component (meanVelocity u) 0) (component (meanVelocity u) 2)
      (component (meanVelocity u) 1) t x| ≤ ε ^ 2 / ((-t) * Real.sqrt (-t)) := by
  have hh := norm_mean_residual_on_cylinder_of_ae (hu.of_le (by simp)) hp
    ht ht0 hx hε heq hE
  rw [averaged_equation_on_cylinder (hu.of_le (by simp)) hp ht hx heq] at hh
  change ‖internalForce u (t, meridian x)‖ ≤ _ at hh
  rw [original_swirl_equation_on_cylinder hu hp ht hx hx0 heq]
  exact (abs_component_le _ 1).trans hh

/-- The actual mean swirl vanishes at the physical axis. -/
theorem original_swirl_axis_zero {u : VelocityField} {a b r t Z : ℝ}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hx : ‖meridian (0, Z)‖ < r) :
    component (meanVelocity u) 1 (t, (0, Z)) = 0 := by
  have hh := mean_equivariant_on_cylinder hu ht hx Real.pi
  have hr : rot Real.pi (meridian (0, Z)) = meridian (0, Z) := by
    ext i
    fin_cases i <;> simp [rot, meridian, pack, coordinateVector]
  rw [hr] at hh
  have h1 := congrArg (fun a : Space => a 1) hh
  simp [rot] at h1
  change meanVelocity u (t, meridian (0, Z)) 1 = 0
  linarith

end Mettapedia.FluidDynamics.NavierStokes.CIVLocalMeanSwirlEquation
