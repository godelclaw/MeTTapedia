import MettapediaNS.CIVMeridianProfiles

/-!
# One smooth field per finite rescaling of the actual fluid

The original fluid is extended only on compact physical cylinders lying
strictly before its terminal time. The upper cutoff is `-lambda^4`, while
the observed times have order `lambda^2`. Consequently one sequence of
extensions agrees with the original fluid on a neighbourhood of every
fixed rescaled cylinder eventually. Its mean and nonlinear internal force
retain that agreement. No individual extension is assumed to be an ancient
NS solution or to solve momentum outside the original physical domain.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitExtensions

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open CIVCirculation CIVCirculationComparison CIVAngularEquation CIVAngularSmooth
open scoped Topology ContDiff

/-- The compact inner-cylinder constructor gives one sequence of
genuine smooth extensions. Its agreement neighbourhoods eventually
cover every fixed normalized rectangle, with all boundary faces. -/
theorem exists_exhausting_extensions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : SpaceTime → E} {ℓ δ c : ℕ → ℝ} {r M : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hμ0 : Tendsto (fun n => ℓ n / δ n) atTop (𝓝 0))
    (hmargin : M < r) (hc : ∀ᶠ n in atTop, |c n| ≤ M) :
    ∃ G : ℕ → SpaceTime → E, ∃ Ω : ℕ → Set SpaceTime,
      (∀ n, ContDiff ℝ ∞ (G n) ∧ IsOpen (Ω n) ∧
        Ω n ⊆ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r ∧
        (∀ q ∈ Ω n, ∀ θ, (q.1, SwirlBudget.rot θ q.2) ∈ Ω n) ∧ EqOn u (G n) (Ω n) ∧
        ((ℓ n) ^ 4 < r ^ 2 / 2 →
          Icc (-(r ^ 2) / 2) (-((ℓ n) ^ 4)) ×ˢ closedBall (0 : Space) ((M + r) / 2) ⊆ Ω n)) ∧
      (∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
        ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x) ∈ Ω n) := by
  classical
  obtain ⟨j, hj⟩ := hc.exists
  have hM : 0 ≤ M := (abs_nonneg (c j)).trans hj
  have hr : 0 < r := hM.trans_lt hmargin
  let ρ := (M + r) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρr : ρ < r := by dsimp [ρ]; linarith
  have hMρ : M < ρ := by dsimp [ρ]; linarith
  have hlocal (n : ℕ) : ∃ g : SpaceTime → E, ∃ V : Set SpaceTime,
      ContDiff ℝ ∞ g ∧ IsOpen V ∧ V ⊆ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r ∧
      (∀ q ∈ V, ∀ θ, (q.1, SwirlBudget.rot θ q.2) ∈ V) ∧ EqOn u g V ∧
      ((ℓ n) ^ 4 < r ^ 2 / 2 →
        Icc (-(r ^ 2) / 2) (-((ℓ n) ^ 4)) ×ˢ closedBall (0 : Space) ρ ⊆ V) := by
    by_cases hn : (ℓ n) ^ 4 < r ^ 2 / 2
    · obtain ⟨V, hV, hclosed, hsub, hrot, g, hg, heq⟩ :=
        CIVLocalCutoff.exists_inner_cylinder_extension ⊤ hu
          (by nlinarith [sq_pos_of_pos hr] : -(r ^ 2) < -(r ^ 2) / 2)
          (by linarith : -(r ^ 2) / 2 < -((ℓ n) ^ 4))
          (neg_neg_of_pos (pow_pos (hℓ n) 4)) hρ hρr
      exact ⟨g, V, hg, hV, hsub, hrot, heq, fun _ => hclosed⟩
    · refine ⟨fun _ => 0, ∅, contDiff_const, isOpen_empty, empty_subset _, ?_, ?_, ?_⟩
      · intro q hq
        exact False.elim hq
      · exact Set.eqOn_empty _ _
      · intro h
        exact False.elim (hn h)
  choose G Ω hdata using hlocal
  refine ⟨G, Ω, ?_, ?_⟩
  · intro n
    exact hdata n
  · intro T L b hb
    have hfour : Tendsto (fun n => (ℓ n) ^ 4) atTop (𝓝 0) := by simpa using hℓ0.pow 4
    have hsquare : Tendsto (fun n => (ℓ n) ^ 2) atTop (𝓝 0) := by simpa using hℓ0.pow 2
    have htime : Tendsto (fun n => (ℓ n) ^ 2 * T) atTop (𝓝 0) := by
      simpa using hsquare.mul_const T
    have hpos : 0 < r ^ 2 / 2 := by positivity
    filter_upwards [hfour.eventually (gt_mem_nhds hpos),
      htime.eventually (gt_mem_nhds hpos), hsquare.eventually (gt_mem_nhds hb),
      CIVOriginalRescaling.eventually_sample_mem_cylinder_of_scales hℓ hℓ0 hμ0 hMρ hc hb]
      with n hn hT hncut hsp t ht x hx
    apply (hdata n).2.2.2.2.2 hn
    have htl := mul_le_mul_of_nonneg_left ht.1 (sq_nonneg (ℓ n))
    have htu := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg (ℓ n))
    have hcut : (ℓ n) ^ 4 ≤ (ℓ n) ^ 2 * b := by
      nlinarith [mul_le_mul_of_nonneg_left hncut.le (sq_nonneg (ℓ n))]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    exact ball_subset_closedBall (hsp t ht x hx).2

/-- Agreement on one physical open rotation-invariant neighbourhood
preserves the original velocity, its SAME mean, and its SAME nonlinear
force, including the germs used for spatial curl and other derivatives. -/
theorem mean_force_germs_of_extension {u v : VelocityField} {Ω : Set SpaceTime}
    (ho : IsOpen Ω) (hr : ∀ z ∈ Ω, ∀ θ, (z.1, SwirlBudget.rot θ z.2) ∈ Ω)
    (heq : EqOn u v Ω) {q : SpaceTime} (hq : q ∈ Ω) :
    u =ᶠ[𝓝 q] v ∧ meanVelocity u =ᶠ[𝓝 q] meanVelocity v ∧
      internalForce u =ᶠ[𝓝 q] internalForce v := by
  have hm := CIVAngularLocal.meanVelocity_eqOn hr heq
  have hf := CIVAngularLocal.reynoldsForce_eqOn ho hr heq
  refine ⟨Filter.mem_of_superset (ho.mem_nhds hq) (fun _ hz => heq hz),
    Filter.mem_of_superset (ho.mem_nhds hq) (fun _ hz => hm hz), ?_⟩
  exact Filter.mem_of_superset (ho.mem_nhds hq) (fun _ hz => hf hz)

/-- The smooth prelimit fields are chosen once. Every fixed rescaled
cylinder eventually observes actual original-fluid germs, rather than
new independently postulated mean and force histories. -/
theorem exists_exhausting_fluid_germs {u : VelocityField} {ℓ δ c : ℕ → ℝ} {r M : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hμ0 : Tendsto (fun n => ℓ n / δ n) atTop (𝓝 0))
    (hmargin : M < r) (hc : ∀ᶠ n in atTop, |c n| ≤ M) :
    ∃ G : ℕ → VelocityField, (∀ n, ContDiff ℝ ∞ (G n)) ∧
      ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
        let q := ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x)
        u =ᶠ[𝓝 q] G n ∧ meanVelocity u =ᶠ[𝓝 q] meanVelocity (G n) ∧
          internalForce u =ᶠ[𝓝 q] internalForce (G n) := by
  obtain ⟨G, Ω, hdata, hcover⟩ := exists_exhausting_extensions hu hℓ hℓ0 hμ0 hmargin hc
  refine ⟨G, fun n => (hdata n).1, ?_⟩
  intro T L b hb
  filter_upwards [hcover T L b hb] with n hn t ht x hx
  exact mean_force_germs_of_extension (hdata n).2.1 (hdata n).2.2.2.1
    (hdata n).2.2.2.2.1 (hn t ht x hx)

/-- The full Cartesian momentum residual preserves neighbourhood
agreement, not only values at the centre of that neighbourhood. -/
theorem residual_eventuallyEq {u v : VelocityField} {p q : PressureField} {z : SpaceTime}
    (hu : u =ᶠ[𝓝 z] v) (hp : p =ᶠ[𝓝 z] q) :
    (fun y : SpaceTime => navierStokesResidual u p y.1 y.2) =ᶠ[𝓝 z]
      (fun y : SpaceTime => navierStokesResidual v q y.1 y.2) := by
  filter_upwards [hu.eventuallyEq_nhds, hp.eventuallyEq_nhds] with y hy hpy
  exact CIVAngularLocal.residual_congr_of_eventuallyEq hy hpy

theorem divergence_eventuallyEq {u v : VelocityField} {z : SpaceTime}
    (hu : u =ᶠ[𝓝 z] v) :
    (fun y : SpaceTime => spatialDivergence u y.1 y.2) =ᶠ[𝓝 z]
      (fun y : SpaceTime => spatialDivergence v y.1 y.2) :=
  hu.eventuallyEq_nhds.mono (fun _ hy => CIVAngularLocal.divergence_congr_of_eventuallyEq hy)

/-- Actual original unforced momentum, physical incompressibility and
the exact essential weighted defect produce one matched prelimit family.
Its local equations hold as GERMS, including the true mean force. The
force amplitude is uniform over each fixed cylinder. These extensions
are not asserted to solve any global forced or unforced equation. -/
theorem exists_exhausting_unforced_fluid_fields {u : VelocityField} {p : PressureField}
    {ℓ δ c : ℕ → ℝ} {r M ε : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hp : ∀ t ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (heq : ∀ t ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r,
      navierStokesResidual u p t y = 0)
    (hdiv : ∀ q ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r, spatialDivergence u q.1 q.2 = 0)
    (hE : ∀ᵐ q ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r),
      weightedDefect u q ≤ ε) (hε : 0 ≤ ε)
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hμ0 : Tendsto (fun n => ℓ n / δ n) atTop (𝓝 0))
    (hmargin : M < r) (hc : ∀ᶠ n in atTop, |c n| ≤ M) :
    ∃ G : ℕ → VelocityField, (∀ n, ContDiff ℝ ∞ (G n)) ∧
      ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
        let q := ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x)
        u =ᶠ[𝓝 q] G n ∧ meanVelocity u =ᶠ[𝓝 q] meanVelocity (G n) ∧
        internalForce u =ᶠ[𝓝 q] internalForce (G n) ∧
        ((fun z : SpaceTime => navierStokesResidual (G n) p z.1 z.2) =ᶠ[𝓝 q] (fun _ => 0)) ∧
        ((fun z : SpaceTime => spatialDivergence (G n) z.1 z.2) =ᶠ[𝓝 q] (fun _ => 0)) ∧
        ((fun z : SpaceTime => navierStokesResidual (meanVelocity (G n)) (meanPressure p) z.1 z.2)
          =ᶠ[𝓝 q] internalForce (G n)) ∧
        ((fun z : SpaceTime => spatialDivergence (meanVelocity (G n)) z.1 z.2)
          =ᶠ[𝓝 q] (fun _ => 0)) ∧
        (ℓ n) ^ 3 * ‖internalForce (G n) q‖ ≤ ε ^ 2 / (b * Real.sqrt b) := by
  obtain ⟨G, hG, hmatch⟩ := exists_exhausting_fluid_germs hu hℓ hℓ0 hμ0 hmargin hc
  refine ⟨G, hG, ?_⟩
  intro T L b hb
  have hprice := CIVOriginalRescaling.eventually_mean_equation_and_force_bound
    (u := u) (p := p) (ℓ := ℓ) (δ := δ) (c := c) (r := r) (M := M)
    (hu.of_le (by simp)) hp heq hE hε hℓ hℓ0 hμ0 hmargin hc (T := T) (L := L) hb
  filter_upwards [hmatch T L b hb, hprice] with n hn hpN t ht x hx
  let q : SpaceTime := ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x)
  have hmem : q ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r := (hpN t ht x hx).1
  have hg := hn t ht x hx
  have horig : (fun z : SpaceTime => navierStokesResidual u p z.1 z.2)
      =ᶠ[𝓝 q] (fun _ => 0) :=
    Filter.mem_of_superset ((CIVLocalCutoff.cylinder_isOpen _ _ _).mem_nhds hmem)
      (fun z hz => heq z.1 hz.1 z.2 hz.2)
  have hdivorig : (fun z : SpaceTime => spatialDivergence u z.1 z.2)
      =ᶠ[𝓝 q] (fun _ => 0) :=
    Filter.mem_of_superset ((CIVLocalCutoff.cylinder_isOpen _ _ _).mem_nhds hmem)
      (fun z hz => hdiv z hz)
  have hmeanorig := CIVAngularSmooth.mean_residual_eventuallyEq_internalForce
    (hu.of_le (by simp)) hp heq hmem
  have hmeandivorig : (fun z : SpaceTime => spatialDivergence (meanVelocity u) z.1 z.2)
      =ᶠ[𝓝 q] (fun _ => 0) := by
    apply Filter.mem_of_superset ((CIVLocalCutoff.cylinder_isOpen _ _ _).mem_nhds hmem)
    intro z hz
    exact CIVAngularLocal.mean_incompressible_on_cylinder (hu.of_le (by simp)) hz.1
      (mem_ball_zero_iff.mp hz.2) (fun y hy => hdiv (z.1, y) ⟨hz.1, hy⟩)
  refine ⟨hg.1, hg.2.1, hg.2.2,
    (residual_eventuallyEq (p := p) (q := p) hg.1 Filter.EventuallyEq.rfl).symm.trans horig,
    (divergence_eventuallyEq hg.1).symm.trans hdivorig,
    (residual_eventuallyEq (p := meanPressure p) (q := meanPressure p)
      hg.2.1 Filter.EventuallyEq.rfl).symm.trans (hmeanorig.trans hg.2.2),
    (divergence_eventuallyEq hg.2.1).symm.trans hmeandivorig, ?_⟩
  have hh := (hpN t ht x hx).2.2
  change (ℓ n) ^ 3 * ‖internalForce u q‖ ≤ ε ^ 2 / (b * Real.sqrt b) at hh
  rw [hg.2.2.eq_of_nhds] at hh
  exact hh

end Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitExtensions
