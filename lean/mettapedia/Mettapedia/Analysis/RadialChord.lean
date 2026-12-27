import Mettapedia.Analysis.RadialRounding
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A leading coefficient of one in radial interpolation

For small discrepancies the unperturbed comparison is unchanged
to first order. For larger discrepancies the inverse norm enters
only in the error. Both conclusions allow different frames at the
two ends, provided all comparisons use a common isometry to identify
the frames along the edge.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.RadialInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Includes any unit choice at the origin. -/
structure Direction (x p : E) : Prop where
  unit : ‖p‖ = 1
  line : ‖x‖ • p = x

variable {x y h k p q : E}

theorem Direction.chord (hp : Direction x p) (hq : Direction y q) :
    ‖x-y‖^2 = (‖x‖ - ‖y‖)^2 + ‖x‖*‖y‖*‖p-q‖^2 := by
  calc
    ‖x-y‖^2 = ‖‖x‖ • p - ‖y‖ • q‖^2 := by rw [hp.line, hq.line]
    _ = _ := by
      rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
        norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (norm_nonneg _), hp.unit, hq.unit]
      ring

theorem Direction.small (hp : Direction x p) (hq : Direction y q) {r : ℝ} (hr : 0 ≤ r)
    (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) : r * ‖p-q‖ ≤ ‖x-y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [hp.chord hq, mul_pow, sq r]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hx hy hr (norm_nonneg _))
    (sq_nonneg _)).trans (le_add_of_nonneg_left (sq_nonneg _))

theorem Direction.large (hp : Direction x p) (hq : Direction y q) :
    ‖x‖ * ‖p-q‖ ≤ 2 * ‖x-y‖ := by
  have he : ‖x‖ • (p-q) = (x-y) + (‖y‖ - ‖x‖) • q := by
    rw [smul_sub, sub_smul, hp.line, hq.line]
    abel
  rw [← Real.norm_of_nonneg (norm_nonneg x), ← norm_smul, he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, hq.unit, mul_one, abs_sub_comm, two_mul]
  exact add_le_add_right (abs_norm_sub_norm_le _ _) _

theorem push_unit (hx : ‖x‖ ≤ 1) (hh : ‖h‖ ≤ 1) : ‖push x h‖ ≤ 1 := by
  rcases le_total (3/4) ‖x‖ with hv|hv
  · rwa [push_off hv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (cutoff_nn x)]
  have he : cutoff x = 3/4 - ‖x‖ := max_eq_right (sub_nonneg.mpr hv)
  linarith [mul_le_mul_of_nonneg_left hh (cutoff_nn x)]

theorem Direction.near (hp : Direction (push x h) p) (hh : ‖h‖ ≤ 1)
    (hq : ‖q‖ = 1) : ‖p-q‖ ≤ 4 * ‖x-q‖ := by
  have hqr : Direction q q := ⟨hq, by rw [hq, one_smul]⟩
  have hc : cutoff x ≤ ‖x-q‖ := by
    apply max_le (norm_nonneg _)
    linarith [norm_sub_norm_le q x, norm_sub_rev x q]
  have hb : ‖push x h - q‖ ≤ 2 * ‖x-q‖ := by
    rw [show push x h - q = x-q + cutoff x • h by unfold push; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (cutoff_nn _)]
    linarith [mul_le_mul_of_nonneg_left hh (cutoff_nn x)]
  have he := hqr.large hp
  rw [hq, one_mul, norm_sub_rev, norm_sub_rev q] at he
  linarith

/-- The weighted error vanishes to second order in the local
discrepancy even if the interpolation passes through the origin.
Here the mesh is a, the linear part is a L and H is the transport error. -/
theorem calibrated {a L R H W : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hLR : L ≤ R) (hR : R ≤ 2) (hH : 0 ≤ H) (hW : 1 ≤ W)
    (hx : 1-4*R ≤ ‖x‖) (hx' : ‖x‖ ≤ 1) (hy : 1-4*R ≤ ‖y‖)
    (hk : ‖k‖ ≤ 1) (hxy : ‖x-y‖ ≤ a*L + H) (hhk : ‖h-k‖ ≤ W*a + H)
    (hp : Direction (push x h) p) (hq : Direction (push y k) q) :
    ‖push x h‖ * max 0 (‖p-q‖ - a*L) ≤ 4096 * W * a * R^2 + 6*H := by
  have hW0 := zero_le_one.trans hW
  have hr := hL.trans hLR
  rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_zero]
  refine max_le (by positivity) ?_
  rcases le_total R (1/16) with hsmall|hlarge
  · have hn : 3/4 ≤ ‖x‖ := by linarith
    have hm : 3/4 ≤ ‖y‖ := by linarith
    rw [push_off hn] at hp ⊢
    rw [push_off hm] at hq
    have he := (hp.small hq (by linarith) hx hy).trans hxy
    have hh : ‖p-q‖ - a*L ≤ 8*a*R^2 + 2*H := by
      have hle : (1-4*R)*(‖p-q‖-a*L) ≤ 4*a*R^2 + H := by
        linarith only [he,mul_le_mul_of_nonneg_left hLR (mul_nonneg ha hr)]
      rcases le_total (‖p-q‖-a*L) 0 with hz|hz
      · exact hz.trans (by positivity)
      linarith only [hle, mul_le_mul_of_nonneg_right
        (show (1:ℝ)/2 ≤ 1-4*R by linarith) hz]
    rw [mul_comm ‖x‖]
    refine (mul_le_mul hh hx' (norm_nonneg _) (by positivity)).trans ?_
    linarith only [hH, mul_le_mul_of_nonneg_right
      (show (8:ℝ) ≤ 4096 * W by linarith) (mul_nonneg ha (sq_nonneg R))]
  · have he := (hp.large hq).trans (mul_le_mul_of_nonneg_left (push_diff hk) (by norm_num))
    have hb : 1 ≤ 256 * R^2 := by nlinarith
    have hw : a ≤ W*a := le_mul_of_one_le_left ha hW
    have hl := mul_le_mul_of_nonneg_left (hLR.trans hR) ha
    have hw' := mul_le_mul_of_nonneg_left hb (mul_nonneg hW0 ha)
    have hw'' := mul_nonneg (mul_nonneg hW0 ha) (sq_nonneg R)
    rw [mul_sub]
    linarith only [he,hxy,hhk,hw,hl,hw',hw'',mul_nonneg (norm_nonneg (push x h))
      (mul_nonneg ha hL)]

open Finset MeasureTheory

private theorem price {u d B : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 ≤ d)
    (he : u * d ≤ B) {p : ℕ} (hp : p ≤ 3) : d^p ≤ B^p * (u^3)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu.le hu' hp)
    (pow_nonneg hd p)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hu.le hd) he p

/-- Pick one perturbation for all three sums. The square sum pays
only for the excess over the prescribed linear part. The cubic sum
and the spatially weighted sum pay for the whole chord. -/
theorem three_costs [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hd : Module.finrank ℝ E = 4)
    {ι : Type*} [Fintype ι] (f : ι → E) (hf : ∀ i, ‖f i‖ ≤ 1) (b : ι → Blend E)
    (L B w : ι → ℝ) (hL : ∀ i, 0 ≤ L i) (hB : ∀ i, 0 ≤ B i) (hw : ∀ i, 0 ≤ w i) :
    ∃ x : Fin 16 → E, (∀ j, ‖x j‖ ≤ 1) ∧ (∀ i, push (f i) ((b i).mix x) ≠ 0) ∧
      ∀ d : ι → ℝ, (∀ i, 0 ≤ d i) →
        (∀ i, ‖push (f i) ((b i).mix x)‖ * max 0 (d i - L i) ≤ B i) →
        (∑ i, max 0 (d i - L i) ^ 2 ≤ 3145728 * ∑ i, B i ^ 2) ∧
        (∑ i, d i ^ 3 ≤ 3145728 * ∑ i, (L i + B i) ^ 3) ∧
        (∑ i, w i * d i ^ 2 ≤ 3145728 * ∑ i, w i * (L i + B i) ^ 2) := by
  let c (t : Fin 3) (i : ι) : ℝ := if t = 0 then B i ^ 2 else
    if t = 1 then (L i + B i) ^ 3 else w i * (L i + B i) ^ 2
  have hc (t i) : 0 ≤ c t i := by
    have := hL i
    have := hB i
    have := hw i
    unfold c
    split_ifs <;> positivity
  obtain ⟨x, hx, hg, hp⟩ := select_many μ hd f b c hc
  refine ⟨x, hx, hg, fun d hdn hdb => ?_⟩
  let u (i : ι) := ‖push (f i) ((b i).mix x)‖
  have hu (i) : 0 < u i := norm_pos_iff.mpr (hg i)
  have hu' (i) : u i ≤ 1 := push_unit (hf i) ((b i).bound hx)
  have he (i) : u i * d i ≤ L i + B i := by
    have h := mul_le_mul_of_nonneg_left (le_max_right 0 (d i - L i)) (hu i).le
    rw [mul_sub] at h
    linarith only [h.trans (hdb i), mul_le_of_le_one_left (hL i) (hu' i)]
  have hs (t) : ∑ i, c t i * (u i ^ 3)⁻¹ ≤ 3145728 * ∑ i, c t i := by
    simpa only [Fintype.card_fin, show 2^20 * (↑(3:ℕ) : ℝ) = 3145728 by norm_num] using hp t
  refine ⟨?_, ?_, ?_⟩
  · have h := hs 0
    simp [c] at h
    exact (sum_le_sum fun i _ => price (hu i) (hu' i) (le_max_left _ _) (hdb i)
      (by decide : 2 ≤ 3)).trans h
  · have h := hs 1
    simp [c] at h
    exact (sum_le_sum fun i _ => price (hu i) (hu' i) (hdn i) (he i) le_rfl).trans h
  · have h := hs 2
    simp [c] at h
    refine le_trans (sum_le_sum fun i _ => ?_) h
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (price (hu i) (hu' i) (hdn i) (he i) (by decide)) (hw i)

end Mettapedia.Analysis.RadialInverse
