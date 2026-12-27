import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Integral

/-!
# Translated inverse moments on a norm ball

For the uniform point of a norm ball of radius one in dimension
`d ≥ 2`, the negative moment of order `d - 1` about any center
is at most `d`. Equality holds at the origin. No inner product
or restriction on the translate is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace Mettapedia.Analysis.RadialInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

local notation "B" => ball (0 : E) 1

variable [Nontrivial E]

def law : Measure E := (μ B)⁻¹ • μ.restrict B

instance : IsProbabilityMeasure (law μ) := by
  have := FiniteDimensional.proper ℝ E
  constructor
  rw [law, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Nontrivial E] in
theorem inside : ∀ᵐ x ∂law μ, ‖x‖ ≤ 1 := by
  have he : ∀ᵐ x ∂μ.restrict B, ‖x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simpa using (mem_ball.mp hx).le
  exact Measure.ae_smul_measure he _

instance : NullSingletonClass (law μ) := by
  constructor
  intro x
  simp [law]

def kernel (p : ℕ) (x : E) : ℝ := (‖x‖ ^ p)⁻¹

lemma centered {p : ℕ} (hd : Module.finrank ℝ E = p + 1) :
    IntegrableOn (kernel p) B μ ∧
    (∫ x in B, kernel p x ∂μ) = (p + 1 : ℝ) * μ.real B := by
  constructor
  · change IntegrableOn (fun x : E => (‖x‖ ^ p)⁻¹) B μ
    rw [integrableOn_fun_norm_addHaar μ (f := fun t => (t ^ p)⁻¹), hd]
    refine (integrableOn_const (s := Ioo (0 : ℝ) 1) (C := (1 : ℝ))
      (by simp)).congr_fun ?_ measurableSet_Ioo
    intro x hx
    simp [mul_inv_cancel₀ (pow_ne_zero p (mem_Ioo.mp hx).1.ne')]
  · let f := (Iio (1 : ℝ)).indicator (fun t => (t ^ p)⁻¹)
    have h (x : E) : (B).indicator (kernel p) x = f ‖x‖ := by
      simp [indicator, f, kernel]
    rw [← integral_indicator measurableSet_ball, funext h, integral_fun_norm_addHaar μ,
      hd, Nat.add_sub_cancel]
    have hrad : (∫ t in Ioi (0 : ℝ), t ^ p • f t) = 1 := by
      trans ∫ t in Ioi (0 : ℝ), (Iio (1 : ℝ)).indicator (fun _ => (1 : ℝ)) t
      · apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        by_cases ht' : t < 1
        · simp [f, ht', mul_inv_cancel₀ (pow_ne_zero p (mem_Ioi.mp ht).ne')]
        · simp [f, ht']
      · rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          inter_comm, Ioi_inter_Iio]
        simp
    rw [hrad, nsmul_eq_mul, smul_eq_mul]
    simp

/-- Translating the singularity does not increase its integral.
The excess over one is supported inside the centered ball. -/
theorem translated {p : ℕ} (hd : Module.finrank ℝ E = p + 1) (c : E) :
    Integrable (fun x => kernel p (c + x)) (law μ) ∧
    (∫ x, kernel p (c + x) ∂law μ) ≤ p + 1 := by
  have := FiniteDimensional.proper ℝ E
  let g := (B).indicator (fun x => kernel p x - 1)
  have hc : IntegrableOn (fun _ => (1 : ℝ)) B μ :=
    integrableOn_const measure_ball_lt_top.ne
  obtain ⟨hb, hi⟩ := centered μ hd
  have hg : Integrable g μ := (hb.sub hc).integrable_indicator measurableSet_ball
  have hg0 (x : E) (hx : x ≠ 0) : 0 ≤ g x := by
    by_cases h : x ∈ B
    · simp only [g, indicator_of_mem h, sub_nonneg]
      have hlt : ‖x‖ < 1 := by simpa using h
      exact one_le_inv₀ (pow_pos (norm_pos_iff.mpr hx) _ ) |>.mpr
        (pow_le_one₀ (norm_nonneg _) hlt.le)
    · simp [g, h]
  have hdom (x : E) : kernel p x ≤ 1 + g x := by
    by_cases h : x ∈ B
    · rw [show g x = kernel p x - 1 from indicator_of_mem h _, add_sub_cancel]
    · have hlt : 1 ≤ ‖x‖ := by simpa using h
      simpa [g, h, kernel] using inv_le_one_of_one_le₀ (one_le_pow₀ (n := p) hlt)
  have hg' := hg.comp_add_left c
  have hsub : Integrable (fun x => 1 + g (c + x)) (μ.restrict B) :=
    hc.add hg'.restrict
  have hker : Integrable (fun x => kernel p (c + x)) (μ.restrict B) := by
    apply hsub.mono' (by unfold kernel; fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (show 0 ≤ kernel p (c + x) by unfold kernel; positivity)]
    exact hdom _
  have hn := measure_ball_pos μ 0 one_pos
  refine ⟨hker.smul_measure (ENNReal.inv_ne_top.mpr hn.ne'), ?_⟩
  have hval : (∫ x in B, kernel p (c + x) ∂μ) ≤ (p + 1 : ℝ) * μ.real B := by
    refine (integral_mono hker hsub (fun x => hdom _)).trans ?_
    rw [integral_add hc hg'.restrict]
    apply (add_le_add_right (setIntegral_le_integral hg'
      (by
        filter_upwards [μ.ae_ne (-c)] with x hx
        exact hg0 _ (by simpa [add_eq_zero_iff_neg_eq, ne_comm] using hx))) _).trans
    rw [integral_add_left_eq_self g c, show (∫ x, g x ∂μ) =
      ∫ x in B, kernel p x - 1 ∂μ from integral_indicator measurableSet_ball,
      integral_sub hb hc, hi]
    exact le_of_eq (by ring)
  rw [law, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
  have hpos := ENNReal.toReal_pos hn.ne' measure_ball_lt_top.ne
  exact (inv_mul_le_iff₀ hpos).mpr (by rw [mul_comm]; exact hval)

/-!
# Projection after a local random perturbation

The samples can be shared by arbitrarily many rows. In each row
one sample must enter with a uniform lower bound on its scale.
The remaining dependence can be nonlinear.
-/

abbrev samples (n : ℕ) := Measure.pi (fun _ : Fin n => law μ)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Nontrivial E] in
lemma kernel_measurable (p : ℕ) : Measurable (kernel (E := E) p) := by
  unfold kernel
  fun_prop

omit [Nontrivial E] in
theorem samples_inside (n : ℕ) :
    ∀ᵐ x ∂samples μ n, ∀ i, ‖x i‖ ≤ 1 := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => law μ) i).quasiMeasurePreserving.ae
    (inside μ)

private lemma one_row {p : ℕ} (hd : Module.finrank ℝ E = p + 1)
    {δ : ℝ} (hδ : 0 < δ) (c : E) {u : E → E} (hu : Measurable u)
    (h : ∀ x, δ * ‖c + x‖ ≤ ‖u x‖) :
    (∀ᵐ x ∂law μ, u x ≠ 0) ∧ Integrable (fun x => kernel p (u x)) (law μ) ∧
    (∫ x, kernel p (u x) ∂law μ) ≤ (δ ^ p)⁻¹ * (p + 1 : ℝ) := by
  have he : ∀ᵐ x ∂law μ, 0 < δ * ‖c + x‖ := by
    filter_upwards [(law μ).ae_ne (-c)] with x hx
    exact mul_pos hδ (norm_pos_iff.mpr (by simpa [add_eq_zero_iff_neg_eq, ne_comm] using hx))
  obtain ⟨hi, hv⟩ := translated μ hd c
  have hb : ∀ᵐ x ∂law μ, kernel p (u x) ≤ (δ ^ p)⁻¹ * kernel p (c + x) := by
    filter_upwards [he] with x hx
    unfold kernel
    rw [← mul_inv, ← mul_pow]
    exact inv_anti₀ (pow_pos hx p) (pow_le_pow_left₀ hx.le (h x) p)
  have hk := hi.const_mul ((δ ^ p)⁻¹)
  have hiu : Integrable (fun x => kernel p (u x)) (law μ) := by
    apply hk.mono' ((kernel_measurable p).comp hu).aestronglyMeasurable
    filter_upwards [hb] with x hx
    rwa [Function.comp_apply, Real.norm_of_nonneg (show 0 ≤ kernel p (u x) by unfold kernel; positivity)]
  refine ⟨he.mono fun x hx => norm_pos_iff.mp (hx.trans_le (h x)), hiu,
    (integral_mono_ae hiu hk hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

theorem shifted_row {p n : ℕ} (hd : Module.finrank ℝ E = p + 1)
    {δ : ℝ} (hδ : 0 < δ) (i : Fin (n+1)) {u : (Fin (n+1) → E) → E} (hu : Measurable u)
    (h : ∀ x, ∃ c, ∀ v, δ * ‖c + v‖ ≤ ‖u (Function.update x i v)‖) :
    (∀ᵐ x ∂samples μ (n+1), u x ≠ 0) ∧
    Integrable (fun x => kernel p (u x)) (samples μ (n+1)) ∧
    (∫ x, kernel p (u x) ∂samples μ (n+1)) ≤ (δ ^ p)⁻¹ * (p + 1 : ℝ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => E) i
  have he : MeasurePreserving e (samples μ (n+1)) ((law μ).prod (samples μ n)) :=
    measurePreserving_piFinSuccAbove _ i
  let f := u ∘ e.symm
  have hf : Measurable f := hu.comp e.symm.measurable
  let g := kernel p ∘ f
  let C := (δ ^ p)⁻¹ * (p + 1 : ℝ)
  have hg : Measurable g := (kernel_measurable p).comp hf
  have hrow (y : Fin n → E) :
      (∀ᵐ x ∂law μ, f (x,y) ≠ 0) ∧ Integrable (fun x => g (x,y)) (law μ) ∧
      (∫ x, g (x,y) ∂law μ) ≤ C := by
    obtain ⟨c, hc⟩ := h (e.symm (0,y))
    apply one_row μ hd hδ c (hf.comp (measurable_id.prodMk measurable_const))
    intro v
    simpa only [f, Function.comp_apply, id_eq, show ∀ x, Function.update (e.symm (0,y)) i x = e.symm (x,y) from
      fun x => Fin.update_insertNth (α := fun _ => E) i (0 : E) x y] using hc v
  have hne : ∀ᵐ z ∂(law μ).prod (samples μ n), f z ≠ 0 := by
    have hm : MeasurableSet {z | f z ≠ 0} := (measurableSet_eq_fun hf measurable_const).compl
    rw [Measure.ae_prod_iff_ae_ae hm, Measure.ae_ae_comm (p := fun x y => f (x,y) ≠ 0) hm]
    exact Filter.Eventually.of_forall fun y => (hrow y).1
  have hint : Integrable g ((law μ).prod (samples μ n)) := by
    rw [integrable_prod_iff' hg.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun y => (hrow y).2.1, ?_⟩
    refine (integrable_const C).mono' (StronglyMeasurable.integral_prod_left
      (f := fun x y => ‖g (x,y)‖) hg.norm.stronglyMeasurable).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have hpos (x : E) : ‖g (x,y)‖ = g (x,y) :=
      Real.norm_of_nonneg (by unfold g Function.comp kernel; positivity)
    simp_rw [hpos]
    exact (hrow y).2.2
  have heq : g ∘ e = fun x => kernel p (u x) := by ext; simp [g, f]
  refine ⟨?_, heq ▸ ((he.integrable_comp_emb e.measurableEmbedding).mpr hint), ?_⟩
  · simpa [f] using he.quasiMeasurePreserving.ae hne
  · rw [← heq]
    change (∫ x, g (e x) ∂samples μ (n+1)) ≤ C
    rw [he.integral_comp' g]
    rw [integral_prod_symm g hint]
    simpa using integral_mono (μ := samples μ n) hint.integral_prod_right
      (integrable_const C) (fun y => (hrow y).2.2)

end Mettapedia.Analysis.RadialInverse
