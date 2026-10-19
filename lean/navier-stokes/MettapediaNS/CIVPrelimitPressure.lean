import MettapediaNS.CIVPressureGauge
import MettapediaNS.CIVPrelimitExtensions

/-!
# Smooth pressures of the actual prelimit family

The existing sequence of velocity extensions is retained. Its whole
physical inner-cylinder coverage identifies the pressure reconstructed
from each velocity with the original pressure up to a time-only gauge.
All momentum statements hold on eventual sampled neighbourhoods. No
equation is imposed on the cutoff region outside physical agreement.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitPressure

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open CIVCirculation CIVCirculationComparison CIVAngularEquation CIVAngularSmooth
open CIVPrelimitExtensions CIVPressureGauge
open scoped Topology ContDiff

/-- The physical observations lie strictly inside the retained
physical windows, so all subsequent identities hold on neighbourhoods. -/
theorem eventually_sample_mem_inner_cylinder {ℓ δ c : ℕ → ℝ} {r M : ℝ}
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hμ0 : Tendsto (fun n => ℓ n / δ n) atTop (𝓝 0))
    (hmargin : M < r) (hc : ∀ᶠ n in atTop, |c n| ≤ M) {T L b : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
      ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x) ∈
        CIVLocalCutoff.cylinder (-(r ^ 2) / 2) (-((ℓ n) ^ 4)) ((M + r) / 2) := by
  obtain ⟨j, hj⟩ := hc.exists
  have hM : 0 ≤ M := (abs_nonneg (c j)).trans hj
  have hr : 0 < r := hM.trans_lt hmargin
  have hMρ : M < (M + r) / 2 := by linarith
  have hpos : 0 < r ^ 2 / 2 := by positivity
  have hsquare : Tendsto (fun n => (ℓ n) ^ 2) atTop (𝓝 0) := by simpa using hℓ0.pow 2
  have htime : Tendsto (fun n => (ℓ n) ^ 2 * T) atTop (𝓝 0) := by
    simpa using hsquare.mul_const T
  filter_upwards [htime.eventually (gt_mem_nhds hpos), hsquare.eventually (gt_mem_nhds hb),
    CIVOriginalRescaling.eventually_sample_mem_cylinder_of_scales hℓ hℓ0 hμ0 hMρ hc hb]
    with n hT hncut hsp t ht x hx
  have htl := mul_le_mul_of_nonneg_left ht.1 (sq_nonneg (ℓ n))
  have htu := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg (ℓ n))
  have hcut : (ℓ n) ^ 4 < (ℓ n) ^ 2 * b := by
    nlinarith [mul_pos (sq_pos_of_pos (hℓ n)) (sub_pos.mpr hncut)]
  exact ⟨⟨by nlinarith, by nlinarith⟩, (hsp t ht x hx).2⟩

/-- The existing pressure reconstruction holds at every point of the
retained physical inner cylinder, including moving observation centers.
No normalized fixed-box cover is used in this local statement. -/
theorem pressure_germs_on_inner_cylinder {u g : VelocityField} {p : PressureField}
    {Ω : Set SpaceTime} {ℓ r M : ℝ}
    (hp : ∀ t ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (heq : ∀ t ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r,
      navierStokesResidual u p t y = 0)
    (hg : ContDiff ℝ ∞ g) (ho : IsOpen Ω)
    (hΩ : Ω ⊆ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r) (huv : EqOn u g Ω)
    (hclosed : Icc (-(r ^ 2) / 2) (-(ℓ ^ 4)) ×ˢ
      closedBall (0 : Space) ((M + r) / 2) ⊆ Ω)
    (hℓ : 0 < ℓ) (hmargin : M < r) {q : SpaceTime}
    (hq : q ∈ CIVLocalCutoff.cylinder (-(r ^ 2) / 2) (-(ℓ ^ 4)) ((M + r) / 2)) :
    (canonicalPressure g =ᶠ[𝓝 q] (fun z => p z - p (z.1, 0))) ∧
      ((fun z : SpaceTime => pressureGradient (canonicalPressure g) z.1 z.2)
        =ᶠ[𝓝 q] (fun z => pressureGradient p z.1 z.2)) ∧
      ((fun z : SpaceTime => navierStokesResidual g (canonicalPressure g) z.1 z.2)
        =ᶠ[𝓝 q] (fun _ => 0)) ∧
      ((fun z : SpaceTime => navierStokesResidual (meanVelocity g)
        (meanPressure (canonicalPressure g)) z.1 z.2) =ᶠ[𝓝 q] internalForce g) := by
  let I := CIVLocalCutoff.cylinder (-(r ^ 2) / 2) (-(ℓ ^ 4)) ((M + r) / 2)
  have hsub : I ⊆ Ω := fun z hz =>
    hclosed ⟨⟨hz.1.1.le, hz.1.2.le⟩, ball_subset_closedBall hz.2⟩
  have horig : I ⊆ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r := hsub.trans hΩ
  have hG (z : SpaceTime) (hz : z ∈ I) : u =ᶠ[𝓝 z] g :=
    Filter.mem_of_superset (ho.mem_nhds (hsub hz)) (fun a ha => huv ha)
  have hlocal : ∀ z ∈ I, navierStokesResidual g p z.1 z.2 = 0 := by
    intro z hz
    rw [← CIVAngularLocal.residual_congr_of_eventuallyEq (hG z hz) Filter.EventuallyEq.rfl]
    exact heq z.1 (horig hz).1 z.2 (horig hz).2
  have hball : ball (0 : Space) ((M + r) / 2) ⊆ ball (0 : Space) r := by
    apply ball_subset_ball
    linarith
  have hpI (s : ℝ) (hs : s ∈ Ioo (-(r ^ 2) / 2) (-(ℓ ^ 4))) :
      ContDiffOn ℝ 1 (fun y : Space => p (s, y)) (ball (0 : Space) ((M + r) / 2)) := by
    have hsorig : s ∈ Ioo (-(r ^ 2)) 0 := by
      constructor
      · linarith [sq_nonneg r, hs.1]
      · linarith [pow_pos hℓ 4, hs.2]
    exact (hp s hsorig).mono hball
  have hproperties : ∀ z ∈ I,
      canonicalPressure g z = p z - p (z.1, 0) ∧
      pressureGradient (canonicalPressure g) z.1 z.2 = pressureGradient p z.1 z.2 ∧
      navierStokesResidual g (canonicalPressure g) z.1 z.2 = 0 := by
    intro z hz
    have hslice := fun y hy => hlocal (z.1, y) ⟨hz.1, hy⟩
    exact ⟨canonicalPressure_eq_sub hg (hpI z.1 hz.1) hslice hz.2,
      canonicalPressure_gradient hg (hpI z.1 hz.1) hslice hz.2,
      canonicalPressure_momentum hg (hpI z.1 hz.1) hslice hz.2⟩
  have hmean : ∀ z ∈ I, navierStokesResidual (meanVelocity g)
      (meanPressure (canonicalPressure g)) z.1 z.2 = internalForce g z := by
    intro z hz
    apply averaged_equation_of_unforced (hg.of_le (by simp))
      ((canonicalPressure_smooth hg).of_le (by simp))
    intro θ _
    exact (hproperties _ (CIVLocalCutoff.cylinder_rot hz θ)).2.2
  have hnhood := (CIVLocalCutoff.cylinder_isOpen _ _ _).mem_nhds hq
  exact ⟨Filter.mem_of_superset hnhood (fun z hz => (hproperties z hz).1),
    Filter.mem_of_superset hnhood (fun z hz => (hproperties z hz).2.1),
    Filter.mem_of_superset hnhood (fun z hz => (hproperties z hz).2.2),
    Filter.mem_of_superset hnhood (fun z hz => hmean z hz)⟩

/-- This is a consumer of the already chosen original-fluid extension
family. The pressure is constructed from that same velocity, and both
the full and averaged momentum equations hold as actual germs. -/
theorem pressure_fields_of_actual_extensions {u : VelocityField} {p : PressureField}
    {G : ℕ → VelocityField} {Ω : ℕ → Set SpaceTime} {ℓ δ c : ℕ → ℝ} {r M : ℝ}
    (hp : ∀ t ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (heq : ∀ t ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r,
      navierStokesResidual u p t y = 0)
    (hdata : ∀ n, ContDiff ℝ ∞ (G n) ∧ IsOpen (Ω n) ∧
      Ω n ⊆ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r ∧
      (∀ q ∈ Ω n, ∀ θ, (q.1, SwirlBudget.rot θ q.2) ∈ Ω n) ∧ EqOn u (G n) (Ω n) ∧
      ((ℓ n) ^ 4 < r ^ 2 / 2 →
        Icc (-(r ^ 2) / 2) (-((ℓ n) ^ 4)) ×ˢ closedBall (0 : Space) ((M + r) / 2) ⊆ Ω n))
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hμ0 : Tendsto (fun n => ℓ n / δ n) atTop (𝓝 0))
    (hmargin : M < r) (hc : ∀ᶠ n in atTop, |c n| ≤ M) :
    (∀ n, ContDiff ℝ ∞ (canonicalPressure (G n)) ∧
      ContDiff ℝ ∞ (meanPressure (canonicalPressure (G n)))) ∧
    ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
      let q := ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x)
      (canonicalPressure (G n) =ᶠ[𝓝 q] (fun z => p z - p (z.1, 0))) ∧
      ((fun z : SpaceTime => pressureGradient (canonicalPressure (G n)) z.1 z.2)
        =ᶠ[𝓝 q] (fun z => pressureGradient p z.1 z.2)) ∧
      ((fun z : SpaceTime => navierStokesResidual (G n) (canonicalPressure (G n)) z.1 z.2)
        =ᶠ[𝓝 q] (fun _ => 0)) ∧
      ((fun z : SpaceTime => navierStokesResidual (meanVelocity (G n))
        (meanPressure (canonicalPressure (G n))) z.1 z.2) =ᶠ[𝓝 q] internalForce (G n)) := by
  refine ⟨fun n => ⟨canonicalPressure_smooth (hdata n).1,
    meanPressure_smooth (canonicalPressure_smooth (hdata n).1)⟩, ?_⟩
  intro T L b hb
  filter_upwards [eventually_sample_mem_inner_cylinder hℓ hℓ0 hμ0 hmargin hc hb]
    with n hn t ht x hx
  have hq := hn t ht x hx
  have hgood : (ℓ n) ^ 4 < r ^ 2 / 2 := by linarith [hq.1.1, hq.1.2]
  exact pressure_germs_on_inner_cylinder hp heq (hdata n).1 (hdata n).2.1
    (hdata n).2.2.1 (hdata n).2.2.2.2.1 ((hdata n).2.2.2.2.2 hgood)
    (hℓ n) hmargin hq

end Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitPressure
