import MettapediaNS.CIVRecedingObservations

/-!
# Pointwise time continuity from actual meridional observations

A normalized compact spatial observation approximates the same scalar
using its original C2 spatial control. Its complete density equation
controls the observation in time. A kernel radius is chosen before the
time increment; the rate uses only actual flux amplitudes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingContinuity

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion
open CIVRecedingGeometry CIVRecedingActual CIVRecedingObservations CIVActualScalarLipschitz
open CIVPrelimitContinuity CIVMollifier
open scoped Topology ContDiff NNReal

/-- Both approximation errors and the complete physical observation
rate are retained on the original source's agreement cylinder. -/
theorem source_time_increment {u g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ a c r C h b ε L : ℝ} {J : Set ℝ}
    (hℓ : 0 < ℓ) (hδ : (ℓ ^ (2 * h)) ^ 2 ≤ 1) (hC : 0 ≤ C) (hb : 0 < b)
    (hgap : 1 ≤ a - L) (hJ : Convex ℝ J)
    (hdata : ∀ t ∈ J, ∀ y ∈ window L,
      SampleData u g ℓ (ℓ ^ (2 * h)) a c r C h b ε t y)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hn : ∀ y, 0 ≤ ψ y) (h1 : (∫ y, ψ y) = 1)
    {x : Plane} {ρ : ℝ} (hρ : 0 ≤ ρ) (hsupp : tsupport ψ ⊆ closedBall x ρ)
    (hball : closedBall x ρ ⊆ window L) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    |actualScalar g ℓ (ℓ ^ (2 * h)) a c (t, x) -
      actualScalar g ℓ (ℓ ^ (2 * h)) a c (s, x)| ≤
      2 * (4 * jetConstant C b) * ρ + sourceObservationCost ψ C b ε * |t - s| := by
  let : (volume : Measure Plane).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  have hK := jetConstant_nonneg hC hb
  have hΘ := (actual_fields_smooth (δ := ℓ ^ (2 * h)) (a := a) (c := c) hg hℓ.ne').1
  have herr (v : ℝ) (hv : v ∈ J) :
      |(∫ y, ψ y * actualScalar g ℓ (ℓ ^ (2 * h)) a c (v, y)) -
        actualScalar g ℓ (ℓ ^ (2 * h)) a c (v, x)| ≤ (4 * jetConstant C b) * ρ := by
    apply average_error hψ.continuous hc
      (hΘ.continuous.comp (continuous_const.prodMk continuous_id)) hn h1
    intro y hy
    have hlip := actual_spatial_lipschitz hg hℓ hδ hC hb (hdata v hv)
    have hh := hlip.dist_le_mul y (hball (hsupp hy)) x (hball (mem_closedBall_self hρ))
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity : 0 ≤ 4 * jetConstant C b)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hsupp hy) (by positivity))
  have heT := herr t ht
  rw [abs_sub_comm] at heT
  have heS := herr s hs
  have hi := actual_observation_increment hg hℓ hδ hC hb hgap hJ hdata hψ hc
    (hsupp.trans hball) hs ht
  calc
    _ ≤ |actualScalar g ℓ (ℓ ^ (2 * h)) a c (t, x) -
        (∫ y, ψ y * actualScalar g ℓ (ℓ ^ (2 * h)) a c (t, y))| +
        |(∫ y, ψ y * actualScalar g ℓ (ℓ ^ (2 * h)) a c (t, y)) -
          actualScalar g ℓ (ℓ ^ (2 * h)) a c (s, x)| := abs_sub_le _ _ _
    _ ≤ |actualScalar g ℓ (ℓ ^ (2 * h)) a c (t, x) -
        (∫ y, ψ y * actualScalar g ℓ (ℓ ^ (2 * h)) a c (t, y))| +
        (|(∫ y, ψ y * actualScalar g ℓ (ℓ ^ (2 * h)) a c (t, y)) -
            (∫ y, ψ y * actualScalar g ℓ (ℓ ^ (2 * h)) a c (s, y))| +
          |(∫ y, ψ y * actualScalar g ℓ (ℓ ^ (2 * h)) a c (s, y)) -
            actualScalar g ℓ (ℓ ^ (2 * h)) a c (s, x)|) := add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ _ := by linarith

/-- At each fixed observation point, one time modulus works for the
whole actual source family on its common compact cylinder. -/
theorem time_equicontinuity_at {u : VelocityField} {G : ℕ → VelocityField}
    {ℓ a c : ℕ → ℝ} {r C h b ε L : ℝ} {J : Set ℝ}
    (hG : ∀ n, ContDiff ℝ ∞ (G n)) (hℓ : ∀ n, 0 < ℓ n)
    (hδ : ∀ n, ((ℓ n) ^ (2 * h)) ^ 2 ≤ 1) (hC : 0 ≤ C) (hb : 0 < b)
    (hgap : ∀ n, 1 ≤ a n - L) (hJ : Convex ℝ J)
    (hdata : ∀ n t, t ∈ J → ∀ y ∈ window L,
      SampleData u (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) r C h b ε t y)
    (x : Plane) {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall x ρ ⊆ window L) :
    ∀ e > 0, ∃ γ > 0, ∀ n s, s ∈ J → ∀ t, t ∈ J → |t - s| < γ →
      |actualScalar (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) (t, x) -
        actualScalar (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) (s, x)| < e := by
  let : (volume : Measure Plane).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  intro e he
  let Lq := 4 * jetConstant C b
  have hLq : 0 ≤ Lq := mul_nonneg (by norm_num) (jetConstant_nonneg hC hb)
  let rad := min (ρ / 4) (e / (16 * (Lq + 1)))
  have hrad : 0 < rad := lt_min (by positivity) (by positivity)
  have hrρ : 2 * rad ≤ ρ := by
    have hh := min_le_left (ρ / 4) (e / (16 * (Lq + 1)))
    change rad ≤ ρ / 4 at hh
    linarith
  have hre : 4 * Lq * rad ≤ e / 4 := by
    have hh := min_le_right (ρ / 4) (e / (16 * (Lq + 1)))
    change rad ≤ e / (16 * (Lq + 1)) at hh
    have hp := (le_div_iff₀ (by positivity : 0 < 16 * (Lq + 1))).mp hh
    nlinarith
  let ψ : Plane → ℝ := fun y => kernel (volume : Measure Plane) rad hrad (y - x)
  have hψ : ContDiff ℝ ∞ ψ := (kernel_smooth rad hrad).comp (contDiff_id.sub contDiff_const)
  have hc : HasCompactSupport ψ :=
    (bump (E := Plane) rad hrad).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subRight x)
  have hsup : tsupport ψ ⊆ closedBall x (2 * rad) := by
    intro y hy
    have hh := tsupport_comp_subset_preimage (kernel (volume : Measure Plane) rad hrad)
      (continuous_id.sub continuous_const) hy
    rw [kernel_tsupport] at hh
    change dist (y - x) 0 ≤ 2 * rad at hh
    simpa only [mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero] using hh
  have hball' : closedBall x (2 * rad) ⊆ window L :=
    (closedBall_subset_closedBall hrρ).trans hball
  have hm : (∫ y, ψ y) = 1 := by
    change (∫ y, kernel (volume : Measure Plane) rad hrad (y - x)) = 1
    rw [integral_sub_right_eq_self, kernel_integral]
  let P := sourceObservationCost ψ C b ε
  have hP : 0 ≤ P := sourceObservationCost_nonneg ψ hC hb
  refine ⟨e / (2 * (P + 1)), by positivity, ?_⟩
  intro n s hs t ht hst
  have hi := source_time_increment (hG n) (hℓ n) (hδ n) hC hb (hgap n) hJ (hdata n)
    hψ hc (fun y => kernel_nonneg rad hrad (y - x)) hm
    (by positivity : 0 ≤ 2 * rad) hsup hball' hs ht
  have hp := (lt_div_iff₀ (by positivity : 0 < 2 * (P + 1))).mp hst
  change _ ≤ 2 * Lq * (2 * rad) + P * |t - s| at hi
  nlinarith [abs_nonneg (t - s)]

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingContinuity
