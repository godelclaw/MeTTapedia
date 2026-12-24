import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Nearly predictable observations under a change of joint law

On a pair of conditionally independent readings the mean squared
difference is twice the loss of squared norm under prediction from
the common input. A small change of the joint law can concentrate
on some directions. Bessel's inequality pays for removing those
directions in dimension, leaving a uniform estimate on a subspace.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Submodule Module Finset
open scoped RealInnerProductSpace

namespace Mettapedia.ProbabilityTheory.PredictionSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A trace bound for all orthonormal lists leaves a common low-cost
subspace. No regularity or quadratic form assumption on the cost is needed. -/
theorem remove (cost : E → ℝ) (t M : ℝ)
    (h : ∀ {k : ℕ} (u : Fin k → E), Orthonormal ℝ u → ∑ i, cost (u i) ≤ M) :
    ∃ W : Submodule ℝ E,
      ((finrank ℝ E : ℝ) - finrank ℝ W) * t ≤ M ∧
        ∀ x ∈ W, ‖x‖ = 1 → cost x ≤ t := by
  classical
  let bad (k : ℕ) := ∃ u : Fin k → E, Orthonormal ℝ u ∧ ∀ i, t < cost (u i)
  have he : bad 0 := by
    refine ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun i ↦ i.elim0⟩
  let n := Nat.findGreatest bad (finrank ℝ E)
  obtain ⟨u,hu,hbad⟩ : bad n := Nat.findGreatest_spec (Nat.zero_le _) he
  let V := span ℝ (Set.range u)
  have hd : finrank ℝ V = n := by
    unfold V
    rw [finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]
  refine ⟨Vᗮ, ?_, ?_⟩
  · have H := V.finrank_add_finrank_orthogonal
    rw [hd] at H
    rw [← H, Nat.cast_add, add_sub_cancel_right]
    have hb := sum_le_sum (s := univ) (fun i _ ↦ (hbad i).le)
    simpa using hb.trans (h u hu)
  · intro x hx h1
    by_contra! h2
    have H : Orthonormal ℝ (Matrix.vecCons x u) :=
      orthonormal_vecCons_iff.mpr ⟨h1, fun i ↦
        (V.mem_orthogonal' x).mp hx _ (subset_span (Set.mem_range_self i)), hu⟩
    have hc : n + 1 ≤ finrank ℝ E := by
      simpa using H.linearIndependent.fintype_card_le_finrank
    apply Nat.findGreatest_is_greatest (P := bad) (Nat.lt_succ_self n) hc
    exact ⟨_, H, Fin.cases (by simpa using h2) (fun i ↦ by simpa using hbad i)⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Squared size of a reading in direction x. -/
def gram (v : Ω → E) (x : E) (ω : Ω) : ℝ := ⟪x, v ω⟫ ^ 2

/-- Paired loss in direction x, normalized so its expectation is the
mean conditional variance for conditionally independent repetitions. -/
def loss (v w : Ω → E) (x : E) (ω : Ω) : ℝ :=
  (⟪x, v ω⟫ - ⟪x, w ω⟫) ^ 2 / 2

omit [FiniteDimensional ℝ E] [MeasurableSpace Ω] in
private theorem loss_le (v w : Ω → E) (x : E) (ω : Ω) :
    loss v w x ω ≤ gram v x ω + gram w x ω := by
  unfold loss gram
  nlinarith only [sq_nonneg (⟪x, v ω⟫ + ⟪x, w ω⟫)]

omit [FiniteDimensional ℝ E] in
private theorem gram_integrable {v : Ω → E} {H : ℝ}
    (hv : ∀ x : E, Measurable fun ω ↦ ⟪x, v ω⟫) (bv : ∀ ω, ‖v ω‖ ^ 2 ≤ H)
    (x : E) (ξ : Measure Ω) [IsFiniteMeasure ξ] : Integrable (gram v x) ξ := by
  unfold gram
  refine (integrable_const (‖x‖ ^ 2 * H)).mono' ((hv x).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    _ = ‖⟪x, v ω⟫‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    _ ≤ (‖x‖ * ‖v ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (bv ω) (sq_nonneg _)

private theorem compare {μ ν σ : Measure Ω} (h : μ ≤ ν + σ)
    {f g : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (hfg : ∀ ω, f ω ≤ g ω)
    (iν : Integrable f ν) (iσ : Integrable f σ) (ig : Integrable g σ) :
    ∫ ω, f ω ∂μ ≤ (∫ ω, f ω ∂ν) + ∫ ω, g ω ∂σ := by
  have H := integral_mono_measure (f := f) h (Filter.Eventually.of_forall hf)
    (integrable_add_measure.mpr ⟨iν, iσ⟩)
  rw [integral_add_measure iν iσ] at H
  exact H.trans (add_le_add_right (integral_mono iσ ig hfg) _)

/-- Transfer an orthonormal family with small prediction loss to a new joint law.
The measure σ can be the absolute difference of the two laws. For N tests with
evaluation sum of squares at most K N the fractional dimension loss is at most
2 K times the mass of σ divided by t, independently of N. -/
theorem transfer {μ ν σ : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure σ] (hμ : μ ≤ ν + σ) (hν : ν ≤ μ + σ)
    (v w : Ω → E) (hv : ∀ x : E, Measurable fun ω ↦ ⟪x, v ω⟫)
    (hw : ∀ x : E, Measurable fun ω ↦ ⟪x, w ω⟫)
    (H r t : ℝ) (bv : ∀ ω, ‖v ω‖ ^ 2 ≤ H) (bw : ∀ ω, ‖w ω‖ ^ 2 ≤ H)
    (hg : ∀ x : E, ‖x‖ = 1 → (∫ ω, gram v x ω ∂μ) = 1)
    (hl : ∀ x : E, ‖x‖ = 1 → (∫ ω, loss v w x ω ∂μ) ≤ r) :
    ∃ W : Submodule ℝ E,
      ((finrank ℝ E : ℝ) - finrank ℝ W) * t ≤ 2 * H * σ.real Set.univ ∧
        ∀ x ∈ W, ‖x‖ = 1 →
          1 - t ≤ (∫ ω, gram v x ω ∂ν) ∧ (∫ ω, loss v w x ω ∂ν) ≤ r + t := by
  let g (x : E) (ω : Ω) := gram v x ω + gram w x ω
  have ig (x : E) (ξ : Measure Ω) [IsFiniteMeasure ξ] : Integrable (g x) ξ :=
    (gram_integrable hv bv x ξ).add (gram_integrable hw bw x ξ)
  have il (x : E) (ξ : Measure Ω) [IsFiniteMeasure ξ] : Integrable (loss v w x) ξ := by
    refine (ig x ξ).mono' ((((hv x).sub (hw x)).pow_const 2).div_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold loss; positivity)]
    exact loss_le v w x ω
  have traceBound {k : ℕ} (u : Fin k → E) (hu : Orthonormal ℝ u) :
      ∑ i, (∫ ω, g (u i) ω ∂σ) ≤ 2 * H * σ.real Set.univ := by
    have I : ∀ i ∈ univ, Integrable (g (u i)) σ := fun i _ ↦ ig _ _
    rw [← integral_finsetSum univ I]
    calc
      _ ≤ ∫ _ : Ω, 2 * H ∂σ := by
        apply integral_mono (integrable_finsetSum univ I) (integrable_const _)
        intro ω
        simp only [g, gram, sum_add_distrib, two_mul]
        apply add_le_add
        · simpa only [Real.norm_eq_abs, sq_abs] using
            (hu.sum_inner_products_le (s := univ) (v ω)).trans (bv ω)
        · simpa only [Real.norm_eq_abs, sq_abs] using
            (hu.sum_inner_products_le (s := univ) (w ω)).trans (bw ω)
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  obtain ⟨W, hW, h⟩ := remove (fun x ↦ ∫ ω, g x ω ∂σ) t _ traceBound
  refine ⟨W, hW, ?_⟩
  intro x hx h1
  have hb : (∫ ω, g x ω ∂σ) ≤ t := h x hx h1
  constructor
  · have he := compare hμ (f := gram v x) (g := g x) (fun _ ↦ sq_nonneg _)
      (fun ω ↦ le_add_of_nonneg_right (sq_nonneg _))
      (gram_integrable hv bv x ν) (gram_integrable hv bv x σ) (ig x σ)
    rw [hg x h1] at he
    exact sub_le_iff_le_add.mpr (he.trans (add_le_add_right hb _))
  · have he := compare hν (f := loss v w x) (g := g x)
      (fun ω ↦ div_nonneg (sq_nonneg _) (by norm_num)) (loss_le v w x)
      (il x μ) (il x σ) (ig x σ)
    exact he.trans (add_le_add (hl x h1) hb)

end Mettapedia.ProbabilityTheory.PredictionSubspace
