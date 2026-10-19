-- Copyright (c) 2026 Scott Armstrong and Vlad Vicol.
-- Released under Apache 2.0 license; see ../licenses/CIVAxisymmetric-LICENSE.
import MettapediaNS.CIVRawLiftEquation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Uniform axis cutoffs in the actual Euclidean lifted coordinates

Adapted from Armstrong--Vicol, `CIV/Zoom/FiniteAxisCutoff.lean`:
https://github.com/scottnarmstrong/CIVAxisymmetric/blob/9f539dc7bf7ddd414d3ef81df539e1bef229f681/CIV/Zoom/FiniteAxisCutoff.lean

Modifications: use time-first coordinates and Euclidean four-dimensional
radial space; prove the projection norm and support estimates in those
coordinates. A fixed smooth bump and an actual continuous linear map
supply derivative bounds. No smoothness of the norm at zero is used.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAxisCutoff

open Set Filter Function MeasureTheory Metric
open CIVPotentialLift CIVPartialDiffusion
open scoped Topology ContDiff

abbrev Radial := EuclideanSpace ℝ (Fin 4)
abbrev Point := ℝ × LiftSpace

/-- Projection onto the actual four radial coordinates. -/
def radialProjection : Point →L[ℝ] Radial :=
  (ContinuousLinearMap.fst ℝ Radial ℝ).comp (ContinuousLinearMap.snd ℝ ℝ LiftSpace)

theorem radialProjection_apply (p : Point) : radialProjection p = p.2.1 := rfl

theorem radialProjection_norm_le : ‖radialProjection‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    simpa only [one_mul, radialProjection_apply] using (norm_fst_le p.2).trans (norm_snd_le p)

def axisBump : ContDiffBump (0 : Radial) := ⟨1, 2, one_pos, one_lt_two⟩

/-- One near the axis and zero outside radius twice the scale. -/
def nearCutoff (ε : ℝ) (p : Point) : ℝ := axisBump ((ε⁻¹ • radialProjection) p)

theorem nearCutoff_smooth (ε : ℝ) : ContDiff ℝ ∞ (nearCutoff ε) :=
  axisBump.contDiff.comp (ε⁻¹ • radialProjection).contDiff

theorem nearCutoff_nonneg (ε : ℝ) (p : Point) : 0 ≤ nearCutoff ε p := axisBump.nonneg

theorem nearCutoff_le_one (ε : ℝ) (p : Point) : nearCutoff ε p ≤ 1 := axisBump.le_one

theorem scaled_projection_norm {ε : ℝ} (hε : 0 < ε) (p : Point) :
    ‖(ε⁻¹ • radialProjection) p‖ = ‖p.2.1‖ / ε := by
  simp only [_root_.smul_apply, radialProjection_apply, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), div_eq_mul_inv]
  ring

theorem nearCutoff_eq_one {ε : ℝ} (hε : 0 < ε) {p : Point} (hp : ‖p.2.1‖ ≤ ε) :
    nearCutoff ε p = 1 := by
  apply axisBump.one_of_mem_closedBall
  simp only [axisBump, mem_closedBall, dist_zero_right, scaled_projection_norm hε]
  exact (div_le_one hε).mpr hp

theorem nearCutoff_eq_zero {ε : ℝ} (hε : 0 < ε) {p : Point} (hp : 2 * ε ≤ ‖p.2.1‖) :
    nearCutoff ε p = 0 := by
  apply axisBump.zero_of_le_dist
  simp only [axisBump, dist_zero_right, scaled_projection_norm hε]
  exact (le_div_iff₀ hε).mpr hp

theorem tsupport_nearCutoff {ε : ℝ} (hε : 0 < ε) :
    tsupport (nearCutoff ε) ⊆ {p | ‖p.2.1‖ ≤ 2 * ε} := by
  refine closure_minimal (fun p hp => ?_)
    (isClosed_le ((continuous_fst.comp continuous_snd).norm) continuous_const)
  by_contra hn
  exact hp (nearCutoff_eq_zero hε (not_le.mp hn).le)

theorem tsupport_offCutoff {ε : ℝ} (hε : 0 < ε) :
    tsupport (fun p => 1 - nearCutoff ε p) ⊆ {p | ε ≤ ‖p.2.1‖} := by
  refine closure_minimal (fun p hp => ?_)
    (isClosed_le continuous_const ((continuous_fst.comp continuous_snd).norm))
  by_contra hn
  exact hp (by change 1 - nearCutoff ε p = 0; rw [nearCutoff_eq_one hε (not_le.mp hn).le, sub_self])

/-- One bound pays all derivatives of order at most two of a fixed
compact smooth function. This is used for both the test and the bump. -/
theorem exists_jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j : ℕ, j ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ A := by
  have hb : ∀ j : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C := fun j =>
    (hc.iteratedFDeriv j).exists_bound_of_continuous
      (hf.continuous_iteratedFDeriv (by simp))
  obtain ⟨C0, h0⟩ := hb 0
  obtain ⟨C1, h1⟩ := hb 1
  obtain ⟨C2, h2⟩ := hb 2
  refine ⟨max (max C0 C1) (max C2 0), le_max_of_le_right (le_max_right _ _), ?_⟩
  intro j hj x
  interval_cases j
  · exact (h0 x).trans (le_max_of_le_left (le_max_left _ _))
  · exact (h1 x).trans (le_max_of_le_left (le_max_right _ _))
  · exact (h2 x).trans (le_max_of_le_right (le_max_left _ _))

theorem axisBump_jet_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ j : ℕ, j ≤ 2 → ∀ X : Radial, ‖iteratedFDeriv ℝ j (axisBump : Radial → ℝ) X‖ ≤ C :=
  exists_jet_bound axisBump.contDiff axisBump.hasCompactSupport

/-- The actual j-th cutoff derivative costs epsilon to the power -j. -/
theorem nearCutoff_jet_le {C : ℝ}
    (hC : ∀ j : ℕ, j ≤ 2 → ∀ X : Radial,
      ‖iteratedFDeriv ℝ j (axisBump : Radial → ℝ) X‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) {j : ℕ} (hj : j ≤ 2) (p : Point) :
    ‖iteratedFDeriv ℝ j (nearCutoff ε) p‖ ≤ C * ε⁻¹ ^ j := by
  rw [show nearCutoff ε = (axisBump : Radial → ℝ) ∘ (ε⁻¹ • radialProjection) from rfl,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ (axisBump.contDiff (n := (⊤ : ℕ∞))) p (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hA : ‖ε⁻¹ • radialProjection‖ ≤ ε⁻¹ := by
    refine (norm_smul_le (ε⁻¹ : ℝ) radialProjection).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    exact (mul_le_mul_of_nonneg_left radialProjection_norm_le (inv_pos.mpr hε).le).trans_eq
      (mul_one _)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (hC j hj _) (pow_le_pow_left₀ (norm_nonneg _) hA j) (by positivity)
    ((norm_nonneg _).trans (hC j hj ((ε⁻¹ • radialProjection) p)))

/-- Product derivatives retain the common choices of the two factors. -/
theorem product_jet_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {x : E} {A B : ℝ} (hA : ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (hB : ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j g x‖ ≤ B) {j : ℕ} (hj : j ≤ 2) :
    ‖iteratedFDeriv ℝ j (fun y => f y * g y) x‖ ≤ 4 * (A * B) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by norm_num))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num))
  refine (norm_iteratedFDeriv_mul_le hf hg x (by simp)).trans ?_
  calc
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (j - i) g x‖ ≤
        ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (A * B) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hA i (hij.trans hj))
        (hB (j - i) ((Nat.sub_le j i).trans hj)) (norm_nonneg _) hA0) (Nat.cast_nonneg _)
    _ = 2 ^ j * (A * B) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ 4 * (A * B) := by
      have h2 : (2 : ℝ) ^ j ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hj
      nlinarith only [h2, mul_nonneg hA0 hB0]

def nearTest (ε : ℝ) (Φ : Point → ℝ) : Point → ℝ := fun p => Φ p * nearCutoff ε p

def offTest (ε : ℝ) (Φ : Point → ℝ) : Point → ℝ := fun p => Φ p * (1 - nearCutoff ε p)

theorem nearTest_smooth {Φ : Point → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (ε : ℝ) :
    ContDiff ℝ ∞ (nearTest ε Φ) := hΦ.mul (nearCutoff_smooth ε)

theorem offTest_smooth {Φ : Point → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (ε : ℝ) :
    ContDiff ℝ ∞ (offTest ε Φ) := hΦ.mul (contDiff_const.sub (nearCutoff_smooth ε))

theorem nearTest_compact {Φ : Point → ℝ} (hc : HasCompactSupport Φ) (ε : ℝ) :
    HasCompactSupport (nearTest ε Φ) := hc.mul_right

theorem offTest_compact {Φ : Point → ℝ} (hc : HasCompactSupport Φ) (ε : ℝ) :
    HasCompactSupport (offTest ε Φ) := hc.mul_right

theorem tsupport_nearTest {ε : ℝ} (hε : 0 < ε) (Φ : Point → ℝ) :
    tsupport (nearTest ε Φ) ⊆ tsupport Φ ∩ {p | ‖p.2.1‖ ≤ 2 * ε} :=
  fun _ hp => ⟨tsupport_mul_subset_left hp, tsupport_nearCutoff hε (tsupport_mul_subset_right hp)⟩

theorem tsupport_offTest {ε : ℝ} (hε : 0 < ε) (Φ : Point → ℝ) :
    tsupport (offTest ε Φ) ⊆ tsupport Φ ∩ {p | ε ≤ ‖p.2.1‖} :=
  fun _ hp => ⟨tsupport_mul_subset_left hp, tsupport_offCutoff hε (tsupport_mul_subset_right hp)⟩

theorem test_split (ε : ℝ) (Φ : Point → ℝ) :
    Φ = fun p => nearTest ε Φ p + offTest ε Φ p := by
  funext p
  dsimp [nearTest, offTest]
  ring

theorem nearTest_jet_le {Φ : Point → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {A C : ℝ}
    (hA : ∀ j : ℕ, j ≤ 2 → ∀ p, ‖iteratedFDeriv ℝ j Φ p‖ ≤ A)
    (hC : ∀ j : ℕ, j ≤ 2 → ∀ X : Radial,
      ‖iteratedFDeriv ℝ j (axisBump : Radial → ℝ) X‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {j : ℕ} (hj : j ≤ 2) (p : Point) :
    ‖iteratedFDeriv ℝ j (nearTest ε Φ) p‖ ≤ 4 * (A * (C * ε⁻¹ ^ 2)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num) 0)
  have hi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  exact product_jet_le hΦ (nearCutoff_smooth ε) (fun i h => hA i h p)
    (fun i h => (nearCutoff_jet_le hC hε h p).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi h) hC0)) hj

end Mettapedia.FluidDynamics.NavierStokes.CIVAxisCutoff
