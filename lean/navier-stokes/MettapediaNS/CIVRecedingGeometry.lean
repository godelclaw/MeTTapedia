import MettapediaNS.CIVPrelimitPressure

/-!
# Actual moving observation domains for a receding axis

The center margin is a Cartesian bound on the complete physical center.
Both offsets shrink, so every fixed translated rectangle lies strictly
inside the retained physical inner cylinder. A fixed-radius cover is
never evaluated at an index-dependent radius.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingGeometry

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVOriginalRescaling
open scoped Topology ContDiff

def window (L : ℝ) : Set Plane := Icc (-L) L ×ˢ Icc (-L) L

def movingSample (ℓ δ a c : ℝ) (x : Plane) : Space :=
  physicalSample ℓ δ c (x.1 + a, x.2)

/-- The Euclidean center norm retains radial as well as axial motion. -/
theorem norm_movingSample_le (ℓ δ a c : ℝ) (x : Plane) :
    ‖movingSample ℓ δ a c x‖ ≤
      ‖pack (ℓ * a) 0 c‖ + |ℓ| * |x.1| + |ℓ / δ| * |x.2| := by
  have he : movingSample ℓ δ a c x =
      pack (ℓ * a) 0 c + pack (ℓ * x.1) 0 ((ℓ / δ) * x.2) := by
    simp only [movingSample, physicalSample, pack, mul_add, add_smul, zero_smul, add_zero]
    abel
  rw [he]
  have hp := norm_pack_radial_axial_le (ℓ * x.1) ((ℓ / δ) * x.2)
  rw [abs_mul, abs_mul] at hp
  exact (norm_add_le _ _).trans (by linarith)

theorem axial_center_le {ℓ a c M : ℝ} (hb : ‖pack (ℓ * a) 0 c‖ ≤ M) : |c| ≤ M := by
  have hh := PiLp.norm_apply_le (pack (ℓ * a) 0 c) 2
  have he : (pack (ℓ * a) 0 c) 2 = c := by
    simp [pack, coordinateVector]
  rw [he, Real.norm_eq_abs] at hh
  exact hh.trans hb

/-- Every fixed translated cylinder lies in the actual retained open
inner domain once the physical offsets and lower time cutoff shrink. -/
theorem eventually_moving_sample_mem_inner {ℓ δ a c : ℕ → ℝ} {r M : ℝ}
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hμ0 : Tendsto (fun n => ℓ n / δ n) atTop (𝓝 0))
    (hmargin : M < r)
    (hcenter : ∀ᶠ n in atTop, ‖pack (ℓ n * a n) 0 (c n)‖ ≤ M)
    {T L b : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ window L,
      ((ℓ n) ^ 2 * t, movingSample (ℓ n) (δ n) (a n) (c n) x) ∈
        CIVLocalCutoff.cylinder (-(r ^ 2) / 2) (-((ℓ n) ^ 4)) ((M + r) / 2) := by
  obtain ⟨j, hj⟩ := hcenter.exists
  have hM : 0 ≤ M := (norm_nonneg _).trans hj
  have hr : 0 < r := hM.trans_lt hmargin
  have hpos : 0 < r ^ 2 / 2 := by positivity
  have hspace : Tendsto (fun n => |ℓ n| * L + |ℓ n / δ n| * L) atTop (𝓝 0) := by
    simpa using (hℓ0.abs.mul_const L).add (hμ0.abs.mul_const L)
  have hsquare : Tendsto (fun n => (ℓ n) ^ 2) atTop (𝓝 0) := by simpa using hℓ0.pow 2
  have htime : Tendsto (fun n => (ℓ n) ^ 2 * T) atTop (𝓝 0) := by
    simpa using hsquare.mul_const T
  filter_upwards [hcenter, hspace.eventually (gt_mem_nhds
      (show 0 < (M + r) / 2 - M by linarith)),
    htime.eventually (gt_mem_nhds hpos), hsquare.eventually (gt_mem_nhds hb)]
    with n hn hs ht hcut t htt x hx
  have hxl : |x.1| ≤ L := abs_le.mpr hx.1
  have hxz : |x.2| ≤ L := abs_le.mpr hx.2
  have hnorm := (norm_movingSample_le (ℓ n) (δ n) (a n) (c n) x).trans
    (add_le_add (add_le_add hn (mul_le_mul_of_nonneg_left hxl (abs_nonneg _)))
      (mul_le_mul_of_nonneg_left hxz (abs_nonneg _)))
  have htl := mul_le_mul_of_nonneg_left htt.1 (sq_nonneg (ℓ n))
  have htu := mul_le_mul_of_nonneg_left htt.2 (sq_nonneg (ℓ n))
  have htc : (ℓ n) ^ 4 < (ℓ n) ^ 2 * b := by
    nlinarith [mul_pos (sq_pos_of_pos (hℓ n)) (sub_pos.mpr hcut)]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [mem_ball_zero_iff]
  linarith

/-- The moving cover follows from the same retained physical-domain
data. No independent observation cover is assumed. -/
theorem moving_cover_of_retained_domains {ℓ δ a c : ℕ → ℝ}
    {Ω : ℕ → Set SpaceTime} {r M : ℝ}
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hμ0 : Tendsto (fun n => ℓ n / δ n) atTop (𝓝 0))
    (hmargin : M < r)
    (hcenter : ∀ᶠ n in atTop, ‖pack (ℓ n * a n) 0 (c n)‖ ≤ M)
    (hclosed : ∀ n, (ℓ n) ^ 4 < r ^ 2 / 2 →
      Icc (-(r ^ 2) / 2) (-((ℓ n) ^ 4)) ×ˢ closedBall (0 : Space) ((M + r) / 2) ⊆ Ω n) :
    ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ window L,
      ((ℓ n) ^ 2 * t, movingSample (ℓ n) (δ n) (a n) (c n) x) ∈
        CIVLocalCutoff.cylinder (-(r ^ 2) / 2) (-((ℓ n) ^ 4)) ((M + r) / 2) ∧
      ((ℓ n) ^ 2 * t, movingSample (ℓ n) (δ n) (a n) (c n) x) ∈ Ω n := by
  intro T L b hb
  filter_upwards [eventually_moving_sample_mem_inner hℓ hℓ0 hμ0 hmargin hcenter
    (T := T) (L := L) hb] with n hn t ht x hx
  have hp := hn t ht x hx
  have hgood : (ℓ n) ^ 4 < r ^ 2 / 2 := by linarith [hp.1.1, hp.1.2]
  exact ⟨hp, hclosed n hgood ⟨⟨hp.1.1.le, hp.1.2.le⟩, ball_subset_closedBall hp.2⟩⟩

theorem eventually_positive_translated_radius {a : ℕ → ℝ}
    (ha : Tendsto a atTop atTop) (L : ℝ) :
    ∀ᶠ n in atTop, ∀ x ∈ window L, 0 < x.1 + a n := by
  filter_upwards [ha.eventually (eventually_gt_atTop L)] with n hn x hx
  linarith [hx.1.1]

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingGeometry
