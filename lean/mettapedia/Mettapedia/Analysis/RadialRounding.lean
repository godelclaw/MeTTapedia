import Mettapedia.Analysis.RadialInverse
import Mathlib.MeasureTheory.Integral.Average

/-!
# Shared perturbations for rounding to a sphere

Perturb the interior only, leaving an entire collar of the sphere
fixed. Even on a grid with repeated vertices one can use the same
sixteen inputs in every row. Each row uses its own convex weights
and orthogonal frames.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset

namespace Mettapedia.Analysis.RadialInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cutoff (x : E) := max 0 (3/4 - ‖x‖)

def push (x h : E) := x + cutoff x • h

omit [NormedSpace ℝ E] in
lemma cutoff_nn (x : E) : 0 ≤ cutoff x := le_max_left _ _

omit [NormedSpace ℝ E] in
lemma cutoff_le (x : E) : cutoff x ≤ 3/4 :=
  max_le (by norm_num) (sub_le_self _ (norm_nonneg _))

omit [NormedSpace ℝ E] in
lemma cutoff_off {x : E} (hx : 3/4 ≤ ‖x‖) : cutoff x = 0 :=
  max_eq_left (sub_nonpos.mpr hx)

lemma push_off {x : E} (hx : 3/4 ≤ ‖x‖) (h : E) : push x h = x := by
  rw [push, cutoff_off hx, zero_smul, add_zero]

lemma push_far {x h : E} (hx : 1/2 ≤ ‖x‖) (hh : ‖h‖ ≤ 1) :
    1/4 ≤ ‖push x h‖ := by
  have hc : cutoff x ≤ 1/4 := max_le (by norm_num) (by linarith)
  have he := norm_sub_le (push x h) (cutoff x • h)
  rw [show push x h - cutoff x • h = x from add_sub_cancel_right _ _,
    norm_smul, Real.norm_of_nonneg (cutoff_nn x)] at he
  linarith [mul_le_mul_of_nonneg_left hh (cutoff_nn x)]

lemma push_diff {x y h k : E} (hk : ‖k‖ ≤ 1) :
    ‖push x h - push y k‖ ≤ 2 * ‖x - y‖ + ‖h - k‖ := by
  have hc : |cutoff x - cutoff y| ≤ ‖x - y‖ := by
    unfold cutoff
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  rw [show push x h - push y k = (x-y) + (cutoff x • (h-k) +
    (cutoff x - cutoff y) • k) by unfold push; rw [smul_sub,sub_smul]; abel]
  refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (cutoff_nn _), Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_right (cutoff_le x) (norm_nonneg (h-k)),
    mul_le_mul_of_nonneg_left hk (abs_nonneg (cutoff x - cutoff y)), norm_nonneg (h-k)]

structure Blend (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  w : Fin 16 → ℝ
  T : Fin 16 → E ≃ₗᵢ[ℝ] E
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

namespace Blend

variable (b : Blend E)

def mix (x : Fin 16 → E) := ∑ i, b.w i • b.T i (x i)

theorem bound {x : Fin 16 → E} (hx : ∀ i, ‖x i‖ ≤ 1) : ‖b.mix x‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_trans ?_ b.total.le)
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (b.nn i), LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_right (b.nn i) (hx i)

private lemma pick : ∃ i, 1/16 ≤ b.w i := by
  by_contra! h
  have ht := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h i)
  rw [b.total] at ht
  norm_num at ht

theorem pivot {f : E} (hf : ‖f‖ ≤ 1/2) :
    ∃ i, ∀ x : Fin 16 → E, ∃ c : E, ∀ v : E,
      1/64 * ‖c + v‖ ≤ ‖push f (b.mix (Function.update x i v))‖ := by
  obtain ⟨i, hi⟩ := b.pick
  let a := cutoff f * b.w i
  have ha : 1/64 ≤ a := by
    have h : 1/4 ≤ cutoff f := le_max_of_le_right (by linarith)
    exact le_trans (by norm_num : (1:ℝ)/64 ≤ 1/4 * (1/16))
      (mul_le_mul h hi (by norm_num) (cutoff_nn _))
  have ha' : 0 < a := by linarith
  refine ⟨i, fun x => ?_⟩
  let u := f + cutoff f • (∑ j ∈ univ.erase i, b.w j • b.T j (x j))
  let c := (b.T i).symm (a⁻¹ • u)
  refine ⟨c, fun v => ?_⟩
  have heq : push f (b.mix (Function.update x i v)) = a • b.T i (c + v) := by
    rw [map_add, smul_add, show b.T i c = a⁻¹ • u from (b.T i).apply_symm_apply _,
      smul_inv_smul₀ ha'.ne', push, mix,
      ← sum_erase_add _ _ (mem_univ i), Function.update_self]
    have hm : (∑ j ∈ univ.erase i, b.w j • b.T j (Function.update x i v j)) =
        ∑ j ∈ univ.erase i, b.w j • b.T j (x j) := by
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [hm, smul_add, smul_smul, ← add_assoc]
  rw [heq, norm_smul, Real.norm_of_nonneg ha'.le, LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem moment (hd : Module.finrank ℝ E = 4) (f : E) :
    (∀ᵐ x ∂samples μ 16, push f (b.mix x) ≠ 0) ∧
    Integrable (fun x => kernel 3 (push f (b.mix x))) (samples μ 16) ∧
    (∫ x, kernel 3 (push f (b.mix x)) ∂samples μ 16) ≤ 2^20 := by
  have hm : Measurable (fun x => push f (b.mix x)) := by
    refine Continuous.measurable ?_
    unfold push mix
    fun_prop
  rcases le_total ‖f‖ (1/2) with hf | hf
  · obtain ⟨i, hi⟩ := b.pivot hf
    obtain ⟨h, hg, hk⟩ := shifted_row μ (n := 15) (p := 3) hd
      (show (0:ℝ) < 1/64 by norm_num) i hm hi
    exact ⟨h, hg, hk.trans (by norm_num)⟩
  · have hu : ∀ᵐ x ∂samples μ 16, 1/4 ≤ ‖push f (b.mix x)‖ :=
      (samples_inside μ 16).mono fun _ hx => push_far hf (b.bound hx)
    have hle : ∀ᵐ x ∂samples μ 16, kernel 3 (push f (b.mix x)) ≤ 64 := by
      filter_upwards [hu] with x hx
      exact (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 3)).trans (by norm_num)
    have hi : Integrable (fun x => kernel 3 (push f (b.mix x))) (samples μ 16) := by
      refine (integrable_const (64 : ℝ)).mono'
        ((kernel_measurable 3).comp hm).aestronglyMeasurable ?_
      filter_upwards [hle] with x hx
      simpa only [Function.comp_apply, Real.norm_of_nonneg
        (show 0 ≤ kernel 3 (push f (b.mix x)) by unfold kernel; positivity)]
    refine ⟨hu.mono fun _ hx => norm_pos_iff.mp (by linarith), hi,
      (integral_mono_ae hi (integrable_const 64) hle).trans ?_⟩
    norm_num

end Blend

/-- A single choice of shifts controls any finite nonnegative weighted sum.
The bound is independent of the number of rows and their correlations. -/
theorem select [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hd : Module.finrank ℝ E = 4)
    {ι : Type*} [Fintype ι] (f : ι → E) (b : ι → Blend E)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ x : Fin 16 → E, (∀ j, ‖x j‖ ≤ 1) ∧ (∀ i, push (f i) ((b i).mix x) ≠ 0) ∧
      ∑ i, w i * (‖push (f i) ((b i).mix x)‖ ^ 3)⁻¹ ≤ 2^20 * ∑ i, w i := by
  let G (i : ι) (x : Fin 16 → E) := w i * kernel 3 (push (f i) ((b i).mix x))
  have hg (i) : Integrable (G i) (samples μ 16) :=
    ((b i).moment μ hd (f i)).2.1.const_mul _
  have ok : ∀ᵐ x ∂samples μ 16, (∀ j, ‖x j‖ ≤ 1) ∧ (∀ i, push (f i) ((b i).mix x) ≠ 0) :=
    (samples_inside μ 16).and (ae_all_iff.mpr fun i => ((b i).moment μ hd (f i)).1)
  obtain ⟨x, hx, hv⟩ := exists_notMem_null_le_integral
    (integrable_finsetSum univ (fun i _ => hg i)) (ae_iff.mp ok)
  have he := not_not.mp hx
  refine ⟨x, he.1, he.2, hv.trans ?_⟩
  rw [integral_finsetSum _ (fun i _ => hg i), mul_sum]
  apply sum_le_sum
  intro i _
  unfold G
  rw [integral_const_mul, mul_comm _ (w i)]
  exact mul_le_mul_of_nonneg_left ((b i).moment μ hd (f i)).2.2 (hw _)

/-- Simultaneous control costs only the number of moment estimates,
even when some of their budgets vanish. -/
theorem select_many [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hd : Module.finrank ℝ E = 4)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → E) (b : ι → Blend E)
    (w : κ → ι → ℝ) (hw : ∀ t i, 0 ≤ w t i) :
    ∃ x : Fin 16 → E, (∀ j, ‖x j‖ ≤ 1) ∧ (∀ i, push (f i) ((b i).mix x) ≠ 0) ∧
      ∀ t, ∑ i, w t i * (‖push (f i) ((b i).mix x)‖ ^ 3)⁻¹ ≤
        2^20 * (Fintype.card κ : ℝ) * ∑ i, w t i := by
  let W (t : κ) := ∑ i, w t i
  have hn (t) : 0 ≤ W t := sum_nonneg fun i _ => hw t i
  let a (i : ι) := ∑ t, w t i / W t
  have ha (i) : 0 ≤ a i := sum_nonneg fun t _ => div_nonneg (hw _ _) (hn _)
  have he : ∑ i, a i ≤ Fintype.card κ := by
    unfold a
    rw [sum_comm]
    have h (t) : ∑ i, w t i / W t ≤ 1 := by
      rw [← sum_div]
      exact div_self_le_one _
    simpa using sum_le_sum (s := univ) (fun t _ => h t)
  obtain ⟨x, hx, hg, hp⟩ := select μ hd f b a ha
  refine ⟨x, hx, hg, fun t => ?_⟩
  have hm (i) : w t i ≤ W t * a i := by
    rcases (hn t).eq_or_lt with hz | hz
    · rw [← hz, zero_mul, hz]
      exact single_le_sum (fun j _ => hw t j) (mem_univ i)
    · rw [← div_le_iff₀' hz]
      exact single_le_sum (f := fun u => w u i / W u)
        (fun u _ => div_nonneg (hw _ _) (hn _)) (mem_univ t)
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hm i)
    (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3)))).trans ?_
  simp_rw [mul_assoc (W t)]
  rw [← mul_sum, mul_comm (W t)]
  exact mul_le_mul_of_nonneg_right (hp.trans (mul_le_mul_of_nonneg_left he
    (by norm_num))) (hn t)

end Mettapedia.Analysis.RadialInverse
