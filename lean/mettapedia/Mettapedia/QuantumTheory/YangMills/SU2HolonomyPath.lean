import Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Simultaneous paths for SU(2) holonomies

Move each Wilson period to its nearer central sign, then move all the signs
in a common circle. The choice at trace zero can be fixed arbitrarily. Every
pairwise commutator stays within its own original Wilson cost throughout.
The bound on speed is independent of the number of periods.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion RealInnerProductSpace
open Set NormedSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2HolonomyPath

open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonCoordinates

private def line (q r : ℍ) (t : ℝ) : ℍ := (1-t) • q + t • r

private lemma norm_bounds {q r : ℍ} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (h : 0 ≤ ⟪q, r⟫) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    1/2 ≤ ‖line q r t‖ ∧ 1-t ≤ ‖line q r t‖ := by
  have ha := ht.1
  have hb := sub_nonneg.mpr ht.2
  have hh : (1-t)^2 + t^2 ≤ ‖line q r t‖^2 := by
    rw [line, norm_add_sq_real, norm_smul, norm_smul, hq, hr, real_inner_smul_left,
      real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith [mul_nonneg hb (mul_nonneg ha h)]
  constructor
  · nlinarith [norm_nonneg (line q r t), sq_nonneg (t-1/2)]
  · nlinarith [norm_nonneg (line q r t), sq_nonneg t]

private lemma normalized_bound (x y : ℍ) (hx : 1/2 ≤ ‖x‖) (hy : 1/2 ≤ ‖y‖) :
    ‖normalize x - normalize y‖ ≤ 4 * ‖x-y‖ := by
  have h : ‖normalize y‖ = 1 := norm_normalize (norm_pos_iff.mp (by linarith))
  have a : ‖x‖ * ‖normalize x - normalize y‖ ≤ 2 * ‖x-y‖ := by
    calc
      _ = ‖‖x‖ • (normalize x - normalize y)‖ := by rw [norm_smul, norm_norm]
      _ = ‖(x-y) + (‖y‖-‖x‖) • normalize y‖ := by
        rw [smul_sub, sub_smul, norm_smul_normalize, norm_smul_normalize]
        congr 1
        abel
      _ ≤ ‖x-y‖ + ‖(‖y‖-‖x‖) • normalize y‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, h, Real.norm_eq_abs, abs_sub_comm]
        linarith [abs_norm_sub_norm_le x y]
  nlinarith [norm_nonneg (normalize x - normalize y)]

private def arc (q r : ℍ) (t : ℝ) : ℍ := normalize (line q r t)

private lemma arc_unit {q r : ℍ} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (h : 0 ≤ ⟪q, r⟫) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖arc q r t‖ = 1 :=
  norm_normalize (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (norm_bounds hq hr h ht).1))

private lemma arc_speed {q r : ℍ} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (h : 0 ≤ ⟪q, r⟫) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖arc q r s - arc q r t‖ ≤ 8 * |s-t| := by
  refine (normalized_bound _ _ (norm_bounds hq hr h hs).1 (norm_bounds hq hr h ht).1).trans ?_
  have e : line q r s - line q r t = (s-t) • (r-q) := by
    simp only [line, sub_smul, one_smul, smul_sub]
    abel
  rw [e, norm_smul, Real.norm_eq_abs]
  have hw : ‖r-q‖ ≤ 2 := by linarith [norm_sub_le r q]
  nlinarith [mul_le_mul_of_nonneg_left hw (abs_nonneg (s-t))]

private lemma arc_zero {q : ℍ} (h : ‖q‖ = 1) (r : ℍ) : arc q r 0 = q := by
  simpa [arc, line] using normalize_eq_self_of_norm_eq_one h

private lemma arc_one (q : ℍ) {r : ℍ} (h : ‖r‖ = 1) : arc q r 1 = r := by
  simpa [arc, line] using normalize_eq_self_of_norm_eq_one h

private def pole (q : ℍ) : ℍ := if 0 ≤ q.re then 1 else -1

private def axis : ℍ := ⟨0, 1, 0, 0⟩

private lemma unit_pole (q : ℍ) : ‖pole q‖ = 1 := by unfold pole; split <;> simp

private lemma unit_axis : ‖axis‖ = 1 := by
  have h : ‖axis‖ * ‖axis‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    norm_num [axis]
  nlinarith [norm_nonneg axis]

private lemma faces_pole (q : ℍ) : 0 ≤ ⟪q, pole q⟫ := by
  unfold pole
  split <;> simp [Quaternion.inner_def] <;> linarith

private lemma axis_pole (q : ℍ) : 0 ≤ ⟪axis, pole q⟫ := by
  unfold pole
  split <;> rw [Quaternion.inner_def] <;>
    simp [mul_neg, mul_one, Quaternion.re_neg] <;> exact le_rfl

private lemma reduce_left {q r : ℍ} (hq : ‖q‖ = 1) (hr : r = 1 ∨ r = -1)
    (h : 0 ≤ ⟪q, r⟫) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (w : ℍ) :
    ‖arc q r t * w - w * arc q r t‖ ≤ ‖q*w-w*q‖ := by
  have hcomm : r * w = w * r := by rcases hr with rfl | rfl <;> simp
  have hu : ‖r‖ = 1 := by rcases hr with rfl | rfl <;> simp
  obtain ⟨h1,h2⟩ := norm_bounds hq hu h ht
  have hp : 0 < ‖line q r t‖ := by linarith
  have e : line q r t * w - w * line q r t = (1-t) • (q*w-w*q) := by
    rw [line, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, hcomm, smul_sub]
    abel
  rw [arc, NormedSpace.normalize, smul_mul_assoc, mul_smul_comm, ← smul_sub, e, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2),
    abs_of_pos (inv_pos.mpr hp), ← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) ((inv_mul_le_iff₀ hp).mpr (by simpa using h2))

private lemma reduce_both {q r y z : ℍ} (hq : ‖q‖ = 1) (hy : ‖y‖ = 1)
    (h : 0 ≤ ⟪q, pole r⟫) (g : 0 ≤ ⟪y, pole z⟫) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖arc q (pole r) t * arc y (pole z) t - arc y (pole z) t * arc q (pole r) t‖ ≤
      ‖q*y-y*q‖ := by
  have hs (x : ℍ) : pole x = 1 ∨ pole x = -1 := by unfold pole; split <;> simp
  refine (reduce_left hq (hs r) h ht _).trans ?_
  rw [norm_sub_rev, norm_sub_rev (q*y)]
  exact reduce_left hy (hs z) g ht q

private def path (q : ℍ) (s : ℝ) : ℍ :=
  if s ≤ 1 then arc q (pole q) s
  else if s ≤ 2 then arc axis (pole q) (2-s)
  else arc axis 1 (s-2)

private lemma axis_one : 0 ≤ ⟪axis, (1 : ℍ)⟫ := by
  rw [Quaternion.inner_def, star_one, mul_one]
  exact le_rfl

private lemma path_unit {q : ℍ} (hq : ‖q‖ = 1) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 3) :
    ‖path q s‖ = 1 := by
  obtain ⟨ha,hb⟩ := hs
  unfold path
  split
  · exact arc_unit hq (unit_pole q) (faces_pole q) ⟨ha, by assumption⟩
  split
  · exact arc_unit unit_axis (unit_pole q) (axis_pole q) ⟨by linarith, by linarith⟩
  · exact arc_unit unit_axis (norm_one (α := ℍ)) axis_one ⟨by linarith, by linarith⟩

private lemma path_cost {q r : ℍ} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 3) :
    ‖path q s * path r s - path r s * path q s‖ ≤ ‖q*r-r*q‖ := by
  unfold path
  split
  · exact reduce_both hq hr (faces_pole q) (faces_pole r) ⟨hs.1, by assumption⟩
  split
  · refine (reduce_both unit_axis unit_axis (axis_pole q) (axis_pole r)
      (t := 2-s) ⟨by linarith, by linarith⟩).trans ?_
    simp
  · simp

private def Speed (f : ℝ → ℍ) (a b : ℝ) : Prop :=
  ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → ‖f s - f t‖ ≤ 8 * (t-s)

private lemma glue {f : ℝ → ℍ} {a b c : ℝ} (h : Speed f a b) (g : Speed f b c) :
    Speed f a c := by
  intro s t hs hst ht
  rcases le_total t b with e|e
  · exact h s t hs hst e
  rcases le_total b s with d|d
  · exact g s t d hst ht
  exact (norm_sub_le_norm_sub_add_norm_sub (f s) (f b) (f t)).trans (by
    linarith [h s b hs d le_rfl, g b t le_rfl e ht])

private lemma path_speed {q : ℍ} (hq : ‖q‖ = 1) : Speed (path q) 0 3 := by
  have a (s : ℝ) (h : s ≤ 1) : path q s = arc q (pole q) s := ite_eq_left h
  have b (s : ℝ) (h : 1 ≤ s) (g : s ≤ 2) : path q s = arc axis (pole q) (2-s) := by
    rcases h.eq_or_lt with rfl|hs
    · rw [a _ le_rfl, show (2:ℝ)-1 = 1 by norm_num, arc_one _ (unit_pole _),
        arc_one _ (unit_pole _)]
    · exact (ite_eq_right hs.not_ge).trans (ite_eq_left g)
  have c (s : ℝ) (h : 2 ≤ s) : path q s = arc axis 1 (s-2) := by
    rcases h.eq_or_lt with rfl|hs
    · rw [b _ (by norm_num) le_rfl, sub_self, arc_zero unit_axis, arc_zero unit_axis]
    · exact (ite_eq_right (by linarith : ¬s ≤ 1)).trans (ite_eq_right hs.not_ge)
  refine glue (b := 1) ?_ (glue (b := 2) ?_ ?_)
  · intro s t hs hst ht
    rw [a s (hst.trans ht), a t ht]
    have w := arc_speed hq (unit_pole q) (faces_pole q) ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at w
  · intro s t hs hst ht
    rw [b s hs (hst.trans ht), b t (hs.trans hst) ht]
    have w := arc_speed unit_axis (unit_pole q) (axis_pole q) (s := 2-s) (t := 2-t)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rwa [show 2-s-(2-t) = t-s by ring, abs_of_nonneg (sub_nonneg.mpr hst)] at w
  · intro s t hs hst ht
    rw [c s hs, c t (hs.trans hst)]
    have w := arc_speed unit_axis (norm_one (α := ℍ)) axis_one (s := s-2) (t := t-2)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rwa [abs_sub_comm, sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.mpr hst)] at w

/-- A common time parameter for all the holonomies. Each individual trajectory
is Lipschitz. The choice of pole need not be continuous in the initial field. -/
theorem simultaneous :
    ∃ γ : ℝ → SU2 → SU2,
      (∀ U, γ 0 U = U) ∧ (∀ U, γ 1 U = 1) ∧
      (∀ (U : SU2) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ 1 →
        ‖quaternion (γ s U) - quaternion (γ t U)‖ ≤ 24 * (t-s)) ∧
      (∀ (U V : SU2) (s : ℝ), s ∈ Icc (0:ℝ) 1 →
        potential (γ s U * γ s V * (γ s U)⁻¹ * (γ s V)⁻¹) ≤
          potential (U * V * U⁻¹ * V⁻¹)) := by
  let γ (s : ℝ) (U : SU2) : SU2 :=
    if hs : s ∈ Icc (0:ℝ) 1 then
      ⟨matrix (path (quaternion U) (3*s)), matrix_mem _
        (path_unit (norm_quaternion U) ⟨by linarith [hs.1], by linarith [hs.2]⟩)⟩
    else U
  have e (U : SU2) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
      quaternion (γ s U) = path (quaternion U) (3*s) := by
    apply matrix_injective
    rw [matrix_quaternion]
    simp only [γ, dite_eq_left hs]
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · intro U
    apply quaternion_injective
    rw [e U ⟨le_rfl, zero_le_one⟩, mul_zero, path, ite_eq_left zero_le_one,
      arc_zero (norm_quaternion U)]
  · intro U
    apply quaternion_injective
    rw [e U ⟨zero_le_one, le_rfl⟩, mul_one, path, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      show (3:ℝ)-2 = 1 by norm_num, arc_one _ norm_one, quaternion_one]
  · intro U s t hs hst ht
    rw [e U ⟨hs,hst.trans ht⟩, e U ⟨hs.trans hst,ht⟩]
    exact (path_speed (norm_quaternion U) (3*s) (3*t) (by linarith) (by linarith)
      (by linarith)).trans (by linarith)
  · intro U V s hs
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    rw [commutator_potential_norm, commutator_potential_norm, e U hs, e V hs]
    exact pow_le_pow_left₀ (norm_nonneg _) (path_cost (norm_quaternion U) (norm_quaternion V)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩) 2

end Mettapedia.QuantumTheory.YangMills.SU2HolonomyPath
