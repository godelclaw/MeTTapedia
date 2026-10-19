import MettapediaNS.CIVAngularLocal
import MettapediaNS.CIVCirculationLimit
import MettapediaNS.CIVCurlForceRescaling
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Original fluid domains under the actual anisotropic sampling

A fixed closed radial--axial rectangle is sampled inside the original
open fluid cylinder once the radial and axial scales are sufficiently
small. The rectangle is fixed before the index is chosen. The same
original weighted defect then bounds the actual angular-mean force on
the entire rectangle, including its axis and boundary faces.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVOriginalRescaling

open Set Filter Function MeasureTheory Metric
open CIVCirculation CIVCirculationComparison CIVAngularEquation
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricResidual (pack)
open scoped Topology ContDiff

/-- The estimate uses the Cartesian Euclidean norm, not the product
norm of the radial--axial parametrization. -/
theorem norm_pack_radial_axial_le (a z : ℝ) : ‖pack a 0 z‖ ≤ |a| + |z| := by
  calc
    ‖pack a 0 z‖ = ‖a • coordinateVector 0 + z • coordinateVector 2‖ := by
      simp only [pack, zero_smul, add_zero]
    _ ≤ ‖a • coordinateVector 0‖ + ‖z • coordinateVector 2‖ := norm_add_le _ _
    _ = |a| + |z| := by
      simp [norm_smul, coordinateVector, PiLp.norm_single, Real.norm_eq_abs]

theorem norm_physicalSample_le (ℓ δ c : ℝ) (x : Plane) :
    ‖physicalSample ℓ δ c x‖ ≤ |ℓ| * |x.1| + |c| + |ℓ / δ| * |x.2| := by
  calc
    ‖physicalSample ℓ δ c x‖ ≤ |ℓ * x.1| + |c + ℓ / δ * x.2| :=
      norm_pack_radial_axial_le _ _
    _ ≤ |ℓ * x.1| + (|c| + |ℓ / δ * x.2|) :=
      add_le_add (le_refl _) (abs_add_le _ _)
    _ = _ := by simp only [abs_mul]; ring

/-- One physical rectangle, including its axis and all closing faces,
lies in the original cylinder under explicit scale and boundary margins. -/
theorem sample_mem_cylinder {ℓ δ c r M T b L t : ℝ} {x : Plane}
    (hℓ : 0 < ℓ) (hb : 0 < b) (hc : |c| ≤ M)
    (hspace : |ℓ| * L + |ℓ / δ| * L + M < r)
    (htime : ℓ ^ 2 * T < r ^ 2)
    (ht : t ∈ Icc (-T) (-b)) (hx : x ∈ box L) :
    (ℓ ^ 2 * t, physicalSample ℓ δ c x) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r := by
  have hℓsq : 0 < ℓ ^ 2 := sq_pos_of_pos hℓ
  have htl := mul_le_mul_of_nonneg_left ht.1 hℓsq.le
  have htu := mul_le_mul_of_nonneg_left ht.2 hℓsq.le
  have htz : ℓ ^ 2 * (-b) < 0 := mul_neg_of_pos_of_neg hℓsq (neg_neg_of_pos hb)
  refine ⟨⟨by nlinarith, htu.trans_lt htz⟩, mem_ball_zero_iff.mpr ?_⟩
  have hR : |x.1| ≤ L := by rw [abs_of_nonneg hx.1.1]; exact hx.1.2
  have hZ : |x.2| ≤ L := abs_le.mpr hx.2
  calc
    ‖physicalSample ℓ δ c x‖ ≤ |ℓ| * |x.1| + |c| + |ℓ / δ| * |x.2| :=
      norm_physicalSample_le ℓ δ c x
    _ ≤ |ℓ| * L + M + |ℓ / δ| * L := by
      gcongr
    _ < r := by linarith

/-- Eventual inclusion has one index for every point of the fixed
closed rectangle. Centres keep a fixed positive margin from the
original spatial boundary. No equation outside that boundary is used. -/
theorem eventually_sample_mem_cylinder_of_scales {ℓ δ c : ℕ → ℝ}
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hμ0 : Tendsto (fun n => ℓ n / δ n) atTop (𝓝 0))
    {r M : ℝ} (hmargin : M < r) (hc : ∀ᶠ n in atTop, |c n| ≤ M)
    {T b L : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
      ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x) ∈
        CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r := by
  have hsmall : Tendsto (fun n => |ℓ n| * L + |ℓ n / δ n| * L) atTop (𝓝 0) := by
    simpa using (hℓ0.abs.mul_const L).add (hμ0.abs.mul_const L)
  have htime : Tendsto (fun n => (ℓ n) ^ 2 * T) atTop (𝓝 0) := by
    simpa using (hℓ0.pow 2).mul_const T
  have hr : 0 < r := by
    obtain ⟨n, hn⟩ := hc.exists
    linarith [abs_nonneg (c n)]
  filter_upwards [hsmall.eventually (gt_mem_nhds (by linarith : 0 < r - M)),
    htime.eventually (gt_mem_nhds (sq_pos_of_pos hr)), hc] with n hn ht hnM t htt x hx
  exact sample_mem_cylinder (hℓ n) hb hnM (by linarith) ht htt hx

/-- The strict upper endpoint on the anisotropy exponent is needed
for the physical axial scale to shrink. -/
theorem axial_scale_eq_rpow {ℓ : ℝ} (hℓ : 0 < ℓ) (h : ℝ) :
    ℓ / ℓ ^ (2 * h) = ℓ ^ (1 - 2 * h) := by
  rw [Real.rpow_sub hℓ, Real.rpow_one]

theorem anisotropic_scales_tendsto_zero {ℓ : ℕ → ℝ}
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    {h : ℝ} (hh : 0 < h) (hhhalf : h < 1 / 2) :
    Tendsto (fun n => (ℓ n) ^ (2 * h)) atTop (𝓝 0) ∧
    Tendsto (fun n => ℓ n / (ℓ n) ^ (2 * h)) atTop (𝓝 0) := by
  refine ⟨hℓ0.rpow_const_nhds_zero (by linarith), ?_⟩
  simp_rw [axial_scale_eq_rpow (hℓ _)]
  exact hℓ0.rpow_const_nhds_zero (by linarith)

/-- The actual CIV powers supply the domain hypothesis of the
finite-cylinder circulation and weak-force arguments. -/
theorem eventually_sample_mem_cylinder {ℓ c : ℕ → ℝ}
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    {h : ℝ} (hh : 0 < h) (hhhalf : h < 1 / 2)
    {r M : ℝ} (hmargin : M < r) (hc : ∀ᶠ n in atTop, |c n| ≤ M)
    {T b L : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
      ((ℓ n) ^ 2 * t, physicalSample (ℓ n) ((ℓ n) ^ (2 * h)) (c n) x) ∈
        CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r :=
  eventually_sample_mem_cylinder_of_scales hℓ hℓ0
    (anisotropic_scales_tendsto_zero hℓ hℓ0 hh hhhalf).2 hmargin hc hb

/-- The lifted weak-force sample and the circulation sample are the
same physical point; the radial lift does not choose a new force. -/
theorem forceSample_eq_physicalSample (ℓ δ c : ℝ) (y : CIVPotentialLift.LiftSpace) :
    CIVCurlForceRescaling.forceSample ℓ δ c y = physicalSample ℓ δ c (‖y.1‖, y.2) := rfl

theorem eventually_forceSample_mem_cylinder {ℓ δ c : ℕ → ℝ}
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hμ0 : Tendsto (fun n => ℓ n / δ n) atTop (𝓝 0))
    {r M : ℝ} (hmargin : M < r) (hc : ∀ᶠ n in atTop, |c n| ≤ M)
    {T b L : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ y : CIVPotentialLift.LiftSpace,
      ‖y.1‖ ≤ L → |y.2| ≤ L →
      ((ℓ n) ^ 2 * t, CIVCurlForceRescaling.forceSample (ℓ n) (δ n) (c n) y) ∈
        CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r := by
  filter_upwards [eventually_sample_mem_cylinder_of_scales hℓ hℓ0 hμ0 hmargin hc hb]
    with n hn t ht y hR hZ
  exact hn t ht (‖y.1‖, y.2) ⟨⟨norm_nonneg _, hR⟩, abs_le.mp hZ⟩

/-- A fixed distance from the terminal time supplies one force
constant, independent of the spatial rectangle and its time depth. -/
theorem force_price_le {ε b s : ℝ} (hb : 0 < b) (hs : b ≤ s) :
    ε ^ 2 / (s * Real.sqrt s) ≤ ε ^ 2 / (b * Real.sqrt b) := by
  have hden : b * Real.sqrt b ≤ s * Real.sqrt s :=
    mul_le_mul hs (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg b) (hb.le.trans hs)
  exact div_le_div_of_nonneg_left (sq_nonneg ε) (mul_pos hb (Real.sqrt_pos.mpr hb)) hden

/-- The actual original-fluid mean equation supplies the normalized
force price at any sampled point that lies in its original cylinder.
Pressure regularity is only spatial on that physical time slice. -/
theorem scaled_mean_residual_le {u : VelocityField} {p : PressureField}
    {r ℓ t b ε : ℝ} {x : Space}
    (hu : ContDiffOn ℝ 2 u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hp : ContDiffOn ℝ 1 (fun y : Space => p (ℓ ^ 2 * t, y)) (ball (0 : Space) r))
    (hℓ : 0 < ℓ) (hb : 0 < b) (ht : t ≤ -b)
    (hpoint : (ℓ ^ 2 * t, x) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r) (hε : 0 ≤ ε)
    (heq : ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p (ℓ ^ 2 * t) y = 0)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r),
      weightedDefect u z ≤ ε) :
    ℓ ^ 3 * ‖navierStokesResidual (meanVelocity u) (meanPressure p) (ℓ ^ 2 * t) x‖ ≤
      ε ^ 2 / (b * Real.sqrt b) := by
  have hs : 0 < -t := by linarith
  have heqt : -(ℓ ^ 2 * (-t)) = ℓ ^ 2 * t := by ring
  have hh := CIVAngularLocal.scaled_norm_mean_residual_on_cylinder_of_ae
    (u := u) (p := p) (a := -(r ^ 2)) (b := 0) (r := r) (ℓ := ℓ) (s := -t) (x := x)
    hu (by simpa only [heqt] using hp) hℓ hs (by simpa only [heqt] using hpoint.1)
    (mem_ball_zero_iff.mp hpoint.2) hε (by simpa only [heqt] using heq) hE
  have hres : ℓ ^ 3 * ‖navierStokesResidual (meanVelocity u) (meanPressure p) (ℓ ^ 2 * t) x‖ ≤
      ε ^ 2 / ((-t) * Real.sqrt (-t)) := by simpa only [heqt] using hh
  exact hres.trans (force_price_le hb (by linarith))

/-- The SAME original solution, mean, fluctuation and Reynolds force
satisfy the mean equation and a uniform cubic force price on each
eventual closed rectangle. No independent prescribed forcing is used. -/
theorem eventually_mean_equation_and_force_bound {u : VelocityField} {p : PressureField}
    {ℓ δ c : ℕ → ℝ} {r M ε : ℝ}
    (hu : ContDiffOn ℝ 2 u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hp : ∀ t ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (heq : ∀ t ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r,
      navierStokesResidual u p t y = 0)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r),
      weightedDefect u z ≤ ε) (hε : 0 ≤ ε)
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hμ0 : Tendsto (fun n => ℓ n / δ n) atTop (𝓝 0))
    (hmargin : M < r) (hc : ∀ᶠ n in atTop, |c n| ≤ M)
    {T b L : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
      let t0 := (ℓ n) ^ 2 * t
      let x0 := physicalSample (ℓ n) (δ n) (c n) x
      (t0, x0) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r ∧
      navierStokesResidual (meanVelocity u) (meanPressure p) t0 x0 =
        CIVAngularMean.reynoldsForce (fun y => u (t0, y)) x0 ∧
      (ℓ n) ^ 3 * ‖CIVAngularMean.reynoldsForce (fun y => u (t0, y)) x0‖ ≤
        ε ^ 2 / (b * Real.sqrt b) := by
  filter_upwards [eventually_sample_mem_cylinder_of_scales hℓ hℓ0 hμ0 hmargin hc hb]
    with n hn t ht x hx
  have hpoint := hn t ht x hx
  have hmean := CIVAngularLocal.averaged_equation_on_cylinder hu (hp _ hpoint.1)
    hpoint.1 (mem_ball_zero_iff.mp hpoint.2) (heq _ hpoint.1)
  refine ⟨hpoint, hmean, ?_⟩
  rw [← hmean]
  exact scaled_mean_residual_le hu (hp _ hpoint.1) (hℓ n) hb ht.2 hpoint hε (heq _ hpoint.1) hE

end Mettapedia.FluidDynamics.NavierStokes.CIVOriginalRescaling
