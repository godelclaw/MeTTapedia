import Mettapedia.Analysis.DominatedJets
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Weighted Taylor sums under averaging and reconstruction

Use the operator norm of each real derivative. Bounds on a segment
control the error after truncation. Uniform estimates of all orders on
a ball recover the function with the same radius.
-/

noncomputable section
set_option autoImplicit false

open Filter Finset MeasureTheory Topology

namespace Mettapedia.Analysis

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω]
    {n : ℕ} {R C : ℝ} {f : E → F} {x y : E}

def taylorCost (n : ℕ) (R : ℝ) (M : ℕ → ℝ) :=
  ∑ k ∈ range (n+1), R^k / k.factorial * M k

/-- This includes the constant term. -/
def taylorSize (n : ℕ) (R : ℝ) (f : E → F) (x : E) :=
  taylorCost n R (fun k => ‖iteratedFDeriv ℝ k f x‖)

theorem term_le_taylorSize (hR : 0 ≤ R) {k : ℕ} (hk : k ≤ n) (f : E → F) (x : E) :
    R^k / k.factorial * ‖iteratedFDeriv ℝ k f x‖ ≤ taylorSize n R f x :=
  single_le_sum (f := fun i => R^i / i.factorial * ‖iteratedFDeriv ℝ i f x‖)
    (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))

theorem value_le_taylorSize (hR : 0 ≤ R) (n : ℕ) (f : E → F) (x : E) :
    ‖f x‖ ≤ taylorSize n R f x := by
  simpa [norm_iteratedFDeriv_zero] using term_le_taylorSize hR (Nat.zero_le n) f x

theorem taylorCost_add_const (n : ℕ) (R : ℝ) (M : ℕ → ℝ) (t : ℝ) :
    taylorCost n R (fun k => M k + t) = taylorCost n R M + t * taylorCost n R (fun _ => 1) := by
  unfold taylorCost
  simp_rw [mul_add, sum_add_distrib, mul_sum, mul_one, mul_comm t]

theorem DominatedJets.taylorSize_le {μ : Measure Ω} {h : Ω → E → F} {s : Set E} {B : Ω → ℝ}
    (H : DominatedJets μ h s n B) (hs : s ∈ 𝓝 x) (hR : 0 ≤ R) :
    taylorSize n R (fun y => ∫ w, h w y ∂μ) x ≤ ∫ w, taylorSize n R (h w) x ∂μ := by
  unfold taylorSize taylorCost
  rw [integral_finsetSum]
  · apply sum_le_sum
    intro k hk
    dsimp only
    rw [integral_const_mul, H.integral hs (Nat.le_of_lt_succ (mem_range.mp hk))]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  · intro k hk
    exact (H.integrable_jet (Nat.le_of_lt_succ (mem_range.mp hk))
      (mem_of_mem_nhds hs)).norm.const_mul _

/-- On a finite-dimensional open parameter domain, a common Taylor
bound on the integrands passes through probability averaging. The
auxiliary domination constant does not enter the conclusion. -/
theorem taylorSize_integral [FiniteDimensional ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set E} {h : Ω → E → F} (hs : IsOpen s) (hx : x ∈ s) (hR : 0 < R)
    (hm : ∀ y ∈ s, StronglyMeasurable fun w => h w y)
    (hf : ∀ w, ∀ y ∈ s, ContDiffAt ℝ n (h w) y)
    (hb : ∀ w, ∀ y ∈ s, taylorSize n R (h w) y ≤ C) :
    ContDiffAt ℝ n (fun y => ∫ w, h w y ∂μ) x ∧
    taylorSize n R (fun y => ∫ w, h w y ∂μ) x ≤ C := by
  let B := ∑ k ∈ range (n+1), |C| / (R^k / k.factorial)
  have H : DominatedJets μ h s n (fun _ => B) := by
    refine ⟨ae_of_all _ hf, fun k hk y hy =>
      (DominatedJets.stronglyMeasurable_jet hs hm hf hk hy).aestronglyMeasurable,
      ae_of_all _ fun w y hy k hk => ?_, integrable_const _⟩
    refine le_trans ?_ (single_le_sum
      (f := fun i => |C| / (R^i / i.factorial)) (fun _ _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_of_le hk)))
    rw [le_div_iff₀' (by positivity)]
    exact ((term_le_taylorSize hR.le hk (h w) y).trans (hb w y hy)).trans (le_abs_self _)
  refine ⟨(H.contDiffOn hs).contDiffAt (hs.mem_nhds hx), (H.taylorSize_le
    (hs.mem_nhds hx) hR.le).trans ?_⟩
  have hn (w) := (norm_nonneg _).trans (value_le_taylorSize hR.le n (h w) x)
  simpa using integral_mono_of_nonneg (μ := μ) (ae_of_all _ hn) (integrable_const C)
    (ae_of_all _ fun w => hb w x hx)

def taylorSeries (f : E → F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun k => (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f x

variable [CompleteSpace F]

/-- A sharp segment estimate. Only the last derivative needs a bound. -/
theorem geometric_remainder (hR : 0 < R)
    (hf : ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ (n + 1) f (x + t • y))
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, R^(n+1) / (n+1).factorial *
      ‖iteratedFDeriv ℝ (n+1) f (x + t • y)‖ ≤ C) :
    ‖f (x + y) - ∑ k ∈ range (n+1), taylorSeries f x k (fun _ => y)‖ ≤
      C * (‖y‖ / R)^(n+1) := by
  let L := C * (‖y‖ / R)^(n+1)
  have he := map_add_eq_sum_add_integral_iteratedFDeriv hf
  rw [he]
  simp only [taylorSeries, smul_apply, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  let g (t : ℝ) := (1-t)^n * ((n+1).factorial * L)
  have hg : Continuous g := by unfold g; fun_prop
  refine le_trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall fun t ht => ?_) (hg.intervalIntegrable _ _)) (by positivity)) ?_
  · have ht' := Set.Ioc_subset_Icc_self ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht'.2) _)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr ht'.2) _)
    refine ((iteratedFDeriv ℝ (n+1) f (x + t • y)).le_opNorm _).trans ?_
    simp only [prod_const, card_univ, Fintype.card_fin]
    have hu := mul_le_mul_of_nonneg_right (hb t ht')
      (show 0 ≤ ((n+1).factorial : ℝ) * (‖y‖ / R)^(n+1) by positivity)
    unfold L
    rw [div_pow] at hu ⊢
    convert hu using 1 <;> field_simp
  · have hi : ∫ t : ℝ in 0..1, (1-t)^n = 1 / ((n:ℝ)+1) := by
      rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^n) 1]
      simp
    unfold g
    rw [intervalIntegral.integral_mul_const, hi, Nat.factorial_succ]
    push_cast
    change _ ≤ L
    exact le_of_eq (by field_simp)


/-- The uniform real bounds recover the original function at every
point inside the radius. No loss from polarization occurs. -/
theorem hasFPowerSeriesOnBall_of_taylorSize (hR : 0 < R)
    (hf : ∀ z ∈ Metric.ball x R, ∀ n : ℕ, ContDiffAt ℝ n f z)
    (hb : ∀ z ∈ Metric.ball x R, ∀ n, taylorSize n R f z ≤ C) :
    HasFPowerSeriesOnBall f (taylorSeries f x) x (ENNReal.ofReal R) := by
  have hr : ENNReal.ofReal R ≤ (taylorSeries f x).radius := by
    refine (taylorSeries f x).le_radius_of_bound (r := Real.toNNReal R) C fun n => ?_
    have he := (term_le_taylorSize hR.le (le_refl n) f x).trans
      (hb x (Metric.mem_ball_self hR) n)
    rw [taylorSeries, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, Real.coe_toNNReal _ hR.le]
    simpa only [div_eq_mul_inv, mul_right_comm, mul_assoc, mul_comm, mul_left_comm] using he
  refine ⟨hr, ENNReal.ofReal_pos.mpr hR, fun {y} hy => ?_⟩
  have hy' : ‖y‖ < R := by simpa [Metric.eball_ofReal, Metric.mem_ball] using hy
  have hs := (taylorSeries f x).summable_norm_apply (x := y) (lt_of_lt_of_le hy hr)
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr
  apply (tendsto_add_atTop_iff_nat 1).mp
  have ht (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : x + t • y ∈ Metric.ball x R := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hy'
  have hu : Tendsto (fun n : ℕ => C * (‖y‖ / R)^(n+1)) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1 (f := fun n => C * (‖y‖ / R)^n)).mpr
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (norm_nonneg y) hR.le) ((div_lt_one hR).mpr hy')).const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hu.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (geometric_remainder (n := n) hR
    (fun t h => by simpa using hf _ (ht t h) (n+1))
    (fun t h => (term_le_taylorSize hR.le le_rfl _ _).trans (hb _ (ht t h) (n+1)))) hn

end Mettapedia.Analysis
