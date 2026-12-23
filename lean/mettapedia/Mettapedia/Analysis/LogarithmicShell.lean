import Mettapedia.Analysis.LatticeQuadrature
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Logarithmic differences of critical lattice sums

A symbol of degree `-d` has a nonintegrable radial singularity. Comparing
two cutoffs on the same integer lattice removes the singular core exactly.
The limit depends only on the integral of the angular trace, even after
adding a compactly supported integrable symbol of order `1-d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace Mettapedia.Analysis.LatticeQuadrature

variable {ι : Type*} [Fintype ι]
local notation "E" => Space ι
local notation "Σ₁" => sphere (0 : E) 1

def angular (f : C(Σ₁, ℝ)) (x : E) :=
  if h : x ≠ 0 then f ⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩ else 0

def cutoff (f : C(Σ₁, ℝ)) (R : ℝ) (x : E) :=
  if ‖x‖ < R then angular f x / ‖x‖ ^ Fintype.card ι else 0

def shell (f : C(Σ₁, ℝ)) (a b : ℝ) (x : E) :=
  angular f x * (Ico a b).indicator (fun r : ℝ => (r ^ Fintype.card ι)⁻¹) ‖x‖

lemma angular_zero (f : C(Σ₁, ℝ)) : angular f 0 = 0 := by simp [angular]

lemma angular_smul (f : C(Σ₁, ℝ)) {c : ℝ} (hc : 0 < c) (x : E) :
    angular f (c • x) = angular f x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [angular, angular, dite_eq_left (smul_ne_zero hc.ne' hx), dite_eq_left hx]
  congr 1
  apply Subtype.ext
  simp [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, hc.ne']

lemma continuousAt_angular (f : C(Σ₁, ℝ)) {x : E} (hx : x ≠ 0) :
    ContinuousAt (angular f) x := by
  let U := ({0}ᶜ : Set E)
  have hc : ContinuousOn (angular f) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : U.domRestrict (angular f) =
        fun y : U => f (homeomorphUnitSphereProd E y).1 := by
      funext y
      rw [domRestrict_apply, angular, dite_eq_left (show (y : E) ≠ 0 from y.property)]
      exact congrArg f (Subtype.ext (homeomorphUnitSphereProd_apply_fst_coe E y).symm)
    rw [he]
    exact f.continuous.comp (homeomorphUnitSphereProd E).continuous.fst
  exact hc.continuousAt (isOpen_compl_singleton.mem_nhds hx)

lemma shell_eq (f : C(Σ₁, ℝ)) {a b : ℝ} (hab : a ≤ b) (x : E) :
    shell f a b x = cutoff f b x - cutoff f a x := by
  simp only [shell, cutoff, indicator, mem_Ico, div_eq_mul_inv]
  by_cases h : ‖x‖ < a
  · simp [h, h.trans_le hab, not_le.mpr h]
  · simp [h, le_of_not_gt h]

lemma admissible_shell (f : C(Σ₁, ℝ)) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Admissible (shell f a b) := by
  refine ⟨by simp [shell, angular_zero], ‖f‖ / a, b, by positivity, ?_⟩
  intro x hx
  have hr : ‖x‖ ∈ Ico a b := by
    by_contra hn
    simp [shell, indicator_of_notMem hn] at hx
  have hn := ha.trans_le hr.1
  have he : ‖angular f x‖ ≤ ‖f‖ := by
    rw [angular, dite_eq_left (norm_pos_iff.mp hn)]
    exact f.norm_coe_le_norm _
  have hd : 0 < Fintype.card ι := by
    by_contra! h
    have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [EuclideanSpace.norm_eq] at hn
  refine ⟨hr.2, ?_⟩
  rw [shell, indicator_of_mem hr, norm_mul, norm_inv, norm_pow, Real.norm_of_nonneg hn.le,
    ← Nat.sub_add_cancel hd, pow_succ]
  calc
    _ = ‖angular f x‖ / ‖x‖ := by simp only [Nat.add_sub_cancel]; field_simp
    _ ≤ _ := div_le_div₀ (norm_nonneg _) he ha hr.1

variable [Nonempty ι]

lemma ae_ne_radius (R : ℝ) : ∀ᵐ x : E, ‖x‖ ≠ R := by
  rw [ae_iff]
  simpa [sphere, dist_zero_right] using (volume : Measure E).addHaar_sphere 0 R

omit [Nonempty ι] in
lemma continuousAt_cutoff (f : C(Σ₁, ℝ)) {x : E} (hx : x ≠ 0) {R : ℝ} (hr : ‖x‖ ≠ R) :
    ContinuousAt (cutoff f R) x := by
  rcases hr.lt_or_gt with h|h
  · apply ((continuousAt_angular f hx).div (continuousAt_id.norm.pow (Fintype.card ι))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))).congr
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
    simp [cutoff, show ‖y‖ < R from hy]
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
    simp [cutoff, (show R < ‖y‖ from hy).not_gt]

lemma ae_continuous_shell (f : C(Σ₁, ℝ)) {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ x, ContinuousAt (shell f a b) x := by
  filter_upwards [ae_ne_radius (ι := ι) 0, ae_ne_radius a, ae_ne_radius b] with x hx ha hb
  have hn := norm_ne_zero_iff.mp hx
  rw [funext (shell_eq f hab)]
  exact (continuousAt_cutoff f hn hb).sub (continuousAt_cutoff f hn ha)

lemma radial_log {d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x : Ioi (0 : ℝ), (Ico a b).indicator (fun r : ℝ => (r ^ d)⁻¹) x
      ∂Measure.volumeIoiPow (d - 1)) = Real.log (b / a) := by
  let g := (Ico a b).indicator (fun r : ℝ => (r ^ d)⁻¹)
  have he : (∫ x : Ioi (0 : ℝ), g x ∂Measure.volumeIoiPow (d - 1)) =
      ∫ x in Ioi (0:ℝ), x ^ (d - 1) * g x := by
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul,
      integral_subtype_comap measurableSet_Ioi fun x => Real.toNNReal (x ^ (d - 1)) • g x,
      setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
    · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
    · exact (measurable_subtype_coe.pow_const _).real_toNNReal
  have hz : (0 : ℝ) ∉ uIcc a b := by simp [uIcc_of_le hab, ha.not_ge]
  rw [he, ← integral_inv hz, intervalIntegral.integral_of_le hab,
    ← integral_Ico_eq_integral_Ioc]
  have hid : (fun x => x ^ (d - 1) * g x) = (Ico a b).indicator (fun x : ℝ => x⁻¹) := by
    ext x
    by_cases h : x ∈ Ico a b
    · have hp := ha.trans_le h.1
      simp only [g, indicator_of_mem h]
      rw [← Nat.sub_add_cancel hd, Nat.add_sub_cancel, pow_succ]
      field_simp
    · simp [g, indicator_of_notMem h]
  rw [hid, setIntegral_indicator measurableSet_Ico,
    inter_eq_right.mpr (show Ico a b ⊆ Ioi 0 from fun _ hx => ha.trans_le hx.1)]

theorem integral_shell (f : C(Σ₁, ℝ)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x, shell f a b x) =
      (∫ u, f u ∂(volume : Measure E).toSphere) * Real.log (b / a) := by
  let g := (Ico a b).indicator (fun r : ℝ => (r ^ Fintype.card ι)⁻¹)
  let H := fun z : Σ₁ × Ioi (0 : ℝ) => f z.1 * g z.2
  calc
    _ = ∫ x : ({0}ᶜ : Set E), H (homeomorphUnitSphereProd E x) ∂((volume : Measure E).comap (↑)) := by
      conv_lhs =>
        rw [← restrict_compl_singleton (μ := volume) 0,
          ← integral_subtype_comap (measurableSet_singleton _).compl (shell f a b)]
      apply integral_congr_ae
      filter_upwards with x
      simp only [H, homeomorphUnitSphereProd_apply_snd_coe, shell, g, angular,
        dite_eq_left (show x.val ≠ 0 from x.property)]
      congr 2
      exact Subtype.ext (homeomorphUnitSphereProd_apply_fst_coe E x).symm
    _ = ∫ z, H z ∂(volume : Measure E).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) :=
      (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) H
    _ = _ := by
      rw [show Module.finrank ℝ E = Fintype.card ι from finrank_euclideanSpace,
        integral_prod_mul f (fun x : Ioi (0 : ℝ) => g x), radial_log Fintype.card_pos ha hab]

/-- The angular density on a bounded frequency ball, summed in integer
coordinates without the central mode. -/
def latticeBall (f : C(Σ₁, ℝ)) (R : ℝ) :=
  ∑' k : ι → ℤ, cutoff f R (point k)

lemma cutoff_summable (f : C(Σ₁, ℝ)) {R : ℝ} (hr : 0 < R) :
    Summable fun k : ι → ℤ => cutoff f R (point k) := by
  let a := min R 1
  have ha : 0 < a := lt_min hr one_pos
  refine ((admissible_shell f ha R).summable (n := 1) one_pos).congr fun k => ?_
  simp only [Nat.cast_one, inv_one, one_smul, one_pow, div_one]
  rw [shell_eq f (show a ≤ R from min_le_left R 1)]
  by_cases hk : point k = 0
  · simp [cutoff, hk, angular_zero]
  · have hlo := (min_le_right R 1).trans (point_lower hk)
    rw [show cutoff f a (point k) = 0 by simp [cutoff, a, hlo.not_gt], sub_zero]

omit [Nonempty ι] in
lemma cutoff_scale (f : C(Σ₁, ℝ)) (a : ℝ) {n : ℕ} (hn : 0 < n) (x : E) :
    cutoff f a ((n : ℝ)⁻¹ • x) / (n : ℝ) ^ Fintype.card ι =
      cutoff f ((n : ℝ) * a) x := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [cutoff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    angular_smul f (inv_pos.mpr hp), inv_mul_lt_iff₀ hp]
  split
  · rw [mul_pow, inv_pow, ← div_mul_eq_div_div, mul_assoc, mul_comm (‖x‖ ^ _),
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hp.ne'), one_mul]
  · simp

lemma mesh_shell (f : C(Σ₁, ℝ)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {n : ℕ} (hn : 0 < n) :
    meshSum n (shell f a b) = latticeBall f (n * b) - latticeBall f (n * a) := by
  have hb := ha.trans_le hab
  unfold meshSum latticeBall
  rw [← (cutoff_summable f (show 0 < n * b by positivity)).tsum_sub
    (cutoff_summable f (show 0 < n * a by positivity))]
  exact tsum_congr fun k => by rw [shell_eq f hab, sub_div, cutoff_scale f _ hn,
    cutoff_scale f _ hn]

theorem tendsto_ball_difference (f : C(Σ₁, ℝ)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun n : ℕ => latticeBall f (n * b) - latticeBall f (n * a)) atTop
      (𝓝 ((∫ u, f u ∂(volume : Measure E).toSphere) * Real.log (b / a))) := by
  rw [← integral_shell f ha hab]
  refine ((admissible_shell f ha b).tendsto (ae_continuous_shell f hab)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mesh_shell f ha hab hn

lemma mesh_decompose (f : C(Σ₁, ℝ)) {G : E → ℝ} (hG : Admissible G) {a : ℝ} (ha : 0 < a)
    {n : ℕ} (hn : 0 < n) :
    meshSum n (cutoff f a + G) = latticeBall f (n * a) + meshSum n G := by
  unfold meshSum latticeBall
  rw [← (cutoff_summable f (show 0 < n * a by positivity)).tsum_add (hG.summable hn)]
  exact tsum_congr fun k => by rw [Pi.add_apply, add_div, cutoff_scale f a hn]

/-- At fixed dilation, only the spherical integral of the critical part
survives the subtraction. Both sums sample the same symbol. -/
theorem tendsto_mesh_difference (f : C(Σ₁, ℝ)) {G : E → ℝ} (hG : Admissible G)
    (hc : ∀ᵐ x, ContinuousAt G x) {a : ℝ} (ha : 0 < a) {b : ℕ} (hb : 0 < b) :
    Tendsto (fun n => meshSum (b * n) (cutoff f a + G) - meshSum n (cutoff f a + G)) atTop
      (𝓝 ((∫ u, f u ∂(volume : Measure E).toSphere) * Real.log b)) := by
  have hl := tendsto_ball_difference f ha
    (show a ≤ b * a from le_mul_of_one_le_left ha.le (by exact_mod_cast hb))
  rw [mul_div_cancel_right₀ _ ha.ne'] at hl
  have ht := hG.tendsto hc
  have hm : Tendsto (fun n => b * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hb) tendsto_id
  have hs := hl.add ((ht.comp hm).sub ht)
  rw [sub_self, add_zero] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, mesh_decompose f hG ha (Nat.mul_pos hb hn),
    mesh_decompose f hG ha hn, Nat.cast_mul]
  rw [← mul_assoc, mul_comm (n : ℝ) (b : ℝ)]
  abel

end Mettapedia.Analysis.LatticeQuadrature
