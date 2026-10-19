import MettapediaNS.CIVMeridionalPointLimits

/-!
# Uniform physical meridional smallness for the original angular mean

A violation supplies actual late physical points. Their square-root time
scale and unchanged centers feed the completed finite/receding point
theorem. Its physical observer contradicts the original lower bound.
No terminal extension, regular surrounding annulus or point regularity
is assumed in this geometric implication.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMeridionalSmallness

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVAngularEquation CIVAngularSmooth
open CIVRecedingPhysicalObservers CIVMeridionalPointLimits
open scoped Topology ContDiff

/-- All four actual physical meridional compression quantities are
o(1/(-t)), uniformly on every fixed closed inner ball. The full original
CIV and weighted-defect hypotheses are retained, including swirl and
both mixed derivative orders. This is a geometric conclusion for the
mean, not a local regularity theorem for the full fluid. -/
private theorem meridian_smallness
    {u : VelocityField} {p : PressureField} {r M C h ε : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hp : ∀ s ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (s, y)) (ball (0 : Space) r))
    (heq : ∀ s ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r,
      navierStokesResidual u p s y = 0)
    (hdiv : ∀ z ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r, spatialDivergence u z.1 z.2 = 0)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r), weightedDefect u z ≤ ε)
    (hε : 0 ≤ ε)
    (hbound : ∀ z : ProfilePoint,
      (z.1, pack z.2.1 0 z.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ z.2.1 → ∀ i : Fin 3,
      |component (meanVelocity u) i z| ≤ C * (-z.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) (component (meanVelocity u) i) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j)
        (directional (spaceDirection k) (component (meanVelocity u) i)) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hM : 0 ≤ M) (hmargin : M < r) (hC : 0 ≤ C) :
    ∀ η : ℝ, 0 < η → ∃ τ ∈ Ioo (-(r ^ 2)) 0,
      ∀ t ∈ Ioo τ 0, ∀ R Z : ℝ, 0 ≤ R → ‖pack R 0 Z‖ ≤ M →
        (-t) * physicalMeridionalSize (meanVelocity u) (t, (R, Z)) < η := by
  classical
  intro η hη
  by_contra hfail
  push Not at hfail
  have hr : 0 < r := hM.trans_lt hmargin
  let d : ℕ → ℝ := fun n => min (r ^ 2 / 2) (1 / ((n : ℝ) + 1))
  have hd (n : ℕ) : -d n ∈ Ioo (-(r ^ 2)) 0 := by
    have hp : 0 < d n := by dsimp [d]; positivity
    have hu : d n ≤ r ^ 2 / 2 := min_le_left _ _
    exact ⟨by nlinarith [sq_pos_of_pos hr], neg_neg_of_pos hp⟩
  choose s hs R Z hR hcenter hbad using fun n : ℕ => hfail (-d n) (hd n)
  have hneg (n : ℕ) : 0 ≤ -s n := (neg_pos.mpr (hs n).2).le
  have hsmall (n : ℕ) : -s n ≤ 1 / ((n : ℝ) + 1) :=
    (by linarith only [(hs n).1] : -s n ≤ d n).trans (min_le_right _ _)
  have hs0 : Tendsto (fun n => -s n) atTop (𝓝 0) :=
    squeeze_zero hneg hsmall tendsto_one_div_add_atTop_nhds_zero_nat
  let ℓ : ℕ → ℝ := fun n => Real.sqrt (-s n)
  let a : ℕ → ℝ := fun n => R n / ℓ n
  have hℓ (n : ℕ) : 0 < ℓ n := Real.sqrt_pos.mpr (neg_pos.mpr (hs n).2)
  have hℓsq (n : ℕ) : (ℓ n) ^ 2 = -s n := Real.sq_sqrt (hneg n)
  have hℓ0 : Tendsto ℓ atTop (𝓝 0) := by
    simpa only [ℓ, Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hs0
  have ha (n : ℕ) : 0 ≤ a n := div_nonneg (hR n) (hℓ n).le
  have hRa (n : ℕ) : ℓ n * a n = R n := by
    dsimp only [a]
    exact mul_div_cancel₀ _ (hℓ n).ne'
  have hcent : ∀ᶠ n in atTop, ‖pack (ℓ n * a n) 0 (Z n)‖ ≤ M :=
    Eventually.of_forall (fun n => by rw [hRa n]; exact hcenter n)
  obtain ⟨σ, _hσ, hlim⟩ := original_point_depletion_subsequence
    hu hp heq hdiv hE hε hbound hℓ hℓ0 ha hh hhhalf hmargin hcent hC
  have hid (n : ℕ) : sample (ℓ n) ((ℓ n) ^ (2 * h)) (Z n) (-1, (a n, 0)) =
      (s n, (R n, Z n)) := by
    simp only [sample, hℓsq, hRa, mul_neg_one, neg_neg, mul_zero, add_zero]
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  rw [hid, hℓsq] at hn
  exact (not_lt_of_ge (hbad (σ n))) hn

private theorem norm_pack_meridian (x : Space) :
    ‖pack (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) 0 (x 2)‖ = ‖x‖ := by
  have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))
  have hh : ‖pack (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) 0 (x 2)‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simpa [pack, coordinateVector] using hsq
  nlinarith [norm_nonneg x, norm_nonneg (pack (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) 0 (x 2))]

/-- The SAME four physical compression quantities obey a uniform
late-time bound at EVERY Cartesian point of a fixed closed inner ball.
The radius is the actual distance to the fixed axis. No regularity of
the full fluid at the terminal time is asserted or assumed. -/
theorem original_uniform_meridional_smallness
    {u : VelocityField} {p : PressureField} {r M C h ε : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hp : ∀ s ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (s, y)) (ball (0 : Space) r))
    (heq : ∀ s ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r,
      navierStokesResidual u p s y = 0)
    (hdiv : ∀ z ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r, spatialDivergence u z.1 z.2 = 0)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r), weightedDefect u z ≤ ε)
    (hε : 0 ≤ ε)
    (hbound : ∀ z : ProfilePoint,
      (z.1, pack z.2.1 0 z.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ z.2.1 → ∀ i : Fin 3,
      |component (meanVelocity u) i z| ≤ C * (-z.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) (component (meanVelocity u) i) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j)
        (directional (spaceDirection k) (component (meanVelocity u) i)) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hM : 0 ≤ M) (hmargin : M < r) (hC : 0 ≤ C) :
    ∀ η : ℝ, 0 < η → ∃ τ ∈ Ioo (-(r ^ 2)) 0,
      ∀ t ∈ Ioo τ 0, ∀ x ∈ closedBall (0 : Space) M,
        (-t) * physicalMeridionalSize (meanVelocity u)
          (t, (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2)) < η := by
  intro η hη
  obtain ⟨τ, hτ, hsmall⟩ := meridian_smallness
    hu hp heq hdiv hE hε hbound hh hhhalf hM hmargin hC η hη
  refine ⟨τ, hτ, ?_⟩
  intro t ht x hx
  apply hsmall t ht _ _ (Real.sqrt_nonneg _)
  rw [norm_pack_meridian]
  simpa only [mem_closedBall, dist_zero_right] using hx

end Mettapedia.FluidDynamics.NavierStokes.CIVMeridionalSmallness
