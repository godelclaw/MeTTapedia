import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Comparing a posterior chain with transitions on local observations

The spaces can change at every step. A transition goes from index i+1
to index i. The observable at index i can keep a full path so far.
Only the actual chain needs a known family of marginals. The comparison
uses a single error envelope for all bounded terminal tests and sums
the costs under these actual marginals.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Finset

namespace Mettapedia.ProbabilityTheory.PosteriorIteration

universe u v
variable {X : ℕ → Type u} {Y : ℕ → Type v}
  [mx : ∀ i, MeasurableSpace (X i)] [my : ∀ i, MeasurableSpace (Y i)]

/-- A chain of conditional laws down to the observed level zero. -/
def chain (K : ∀ i, Kernel (X (i+1)) (X i)) : (n : ℕ) → Kernel (X n) (X 0)
  | 0 => Kernel.id
  | i+1 => chain K i ∘ₖ K i

instance chain_markov (K : ∀ i, Kernel (X (i+1)) (X i))
    [∀ i, IsMarkovKernel (K i)] (n : ℕ) : IsMarkovKernel (chain K n) := by
  induction n with
  | zero => rw [chain]; infer_instance
  | succ i ih => rw [chain]; infer_instance

section
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Full variation control in the dual formulation with real tests. -/
def Compares (μ ν : Measure A) (δ : ℝ) : Prop :=
  ∀ f : A → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ δ

private lemma unit_integrable (μ : Measure A) [IsProbabilityMeasure μ]
    {f : A → ℝ} (hf : Measurable f) (hu : ∀ x, |f x| ≤ 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (.of_forall fun x => by simpa using hu x)

private lemma unit_integral (μ : Measure A) [IsProbabilityMeasure μ]
    {f : A → ℝ} (hu : ∀ x, |f x| ≤ 1) : |∫ x, f x ∂μ| ≤ 1 := by
  have he : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1 := .of_forall fun x => by simpa using hu x
  simpa using norm_integral_le_of_norm_le_const he

lemma integrate_step {K : Kernel A B} {μ : Measure A} {ν : Measure B}
    (hk : K ∘ₘ μ = ν) {f : B → ℝ} (hf : Integrable f ν) :
    (∫ x, ∫ y, f y ∂K x ∂μ) = ∫ y, f y ∂ν := by
  rw [← hk, Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [Kernel.integral_comp hf, Kernel.const_apply]

end

variable (K : ∀ i, Kernel (X (i+1)) (X i)) (D : ∀ i, Kernel (Y (i+1)) (Y i))
    (p : ∀ i, X i → Y i) (e : ∀ i, X (i+1) → ℝ)

/-- The single-step costs are propagated using the true transitions. -/
def cost : (n : ℕ) → X n → ℝ
  | 0 => fun _ => 0
  | i+1 => fun x => (∫ y, cost i y ∂K i x) + e i x

lemma cost_measurable (he : ∀ i, Measurable (e i)) (n : ℕ) :
    Measurable (cost K e n) := by
  induction n with
  | zero => rw [cost]; exact measurable_const
  | succ i ih =>
    rw [cost]
    exact ih.stronglyMeasurable.integral_kernel.measurable.add (he i)

variable [∀ i, IsMarkovKernel (K i)] [∀ i, IsMarkovKernel (D i)]

lemma cost_bound (he : ∀ i x, |e i x| ≤ 2) (n : ℕ) (x : X n) :
    |cost K e n x| ≤ 2 * n := by
  induction n with
  | zero => simp [cost]
  | succ i ih =>
    have hb : ∀ᵐ y ∂K i x, ‖cost K e i y‖ ≤ 2 * (i : ℝ) :=
      .of_forall fun y => by simpa using ih y
    rw [cost]
    refine (abs_add_le _ _).trans ?_
    have ht := norm_integral_le_of_norm_le_const hb
    simp only [Real.norm_eq_abs, probReal_univ, mul_one] at ht
    push_cast
    linarith [he i x]

lemma cost_integrable (he : ∀ i, Measurable (e i)) (hb : ∀ i x, |e i x| ≤ 2)
    (n : ℕ) (μ : Measure (X n)) [IsProbabilityMeasure μ] : Integrable (cost K e n) μ :=
  Integrable.of_bound (cost_measurable K e he n).aestronglyMeasurable (2*n)
    (.of_forall fun x => by simpa using cost_bound K e hb n x)

theorem expected_cost (he : ∀ i, Measurable (e i)) (hb : ∀ i x, |e i x| ≤ 2)
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hp : ∀ i, K i ∘ₘ μ (i+1) = μ i) (n : ℕ) :
    (∫ x, cost K e n x ∂μ n) = ∑ i ∈ range n, ∫ x, e i x ∂μ (i+1) := by
  induction n with
  | zero => simp [cost]
  | succ i ih =>
    have hc := cost_integrable K e he hb i (μ i)
    have hcomp := hc
    rw [← hp i, Measure.comp_eq_comp_const_apply] at hcomp
    have hu := hcomp.integral_comp
    rw [Kernel.const_apply] at hu
    have hu' : Integrable (e i) (μ (i+1)) :=
      Integrable.of_bound (he i).aestronglyMeasurable 2
        (.of_forall fun x => by simpa using hb i x)
    simp only [cost, sum_range_succ]
    rw [integral_add hu hu', integrate_step (hp i) hc, ih]

/-- The same error envelope works simultaneously for every measurable
test of norm at most one. Taking the supremum can therefore precede
averaging over the conditioning field. -/
theorem chain_compares (hp : ∀ i, Measurable (p i))
    (he : ∀ i, Measurable (e i)) (hb : ∀ i x, |e i x| ≤ 2)
    (hs : ∀ i x, Compares ((K i x).map (p i)) (D i (p (i+1) x)) (e i x))
    (n : ℕ) (x : X n) :
    Compares (((chain K n) x).map (p 0)) (chain D n (p n x)) (cost K e n x) := by
  induction n with
  | zero =>
    intro f hf _
    rw [chain, chain, Kernel.id_apply, Kernel.id_apply, Measure.map_dirac' (hp 0)]
    simp [cost]
  | succ i ih =>
    intro f hf hf'
    let A (y : X i) := ∫ z, f (p 0 z) ∂chain K i y
    let B (y : Y i) := ∫ z, f z ∂chain D i y
    have hA : Measurable A :=
      (hf.comp (hp 0)).stronglyMeasurable.integral_kernel.measurable
    have hB : Measurable B := hf.stronglyMeasurable.integral_kernel.measurable
    have ha (y : X i) : |A y| ≤ 1 := unit_integral _ (fun z => hf' (p 0 z))
    have hB' (y : Y i) : |B y| ≤ 1 := unit_integral _ hf'
    have h₀ (y : X i) : |A y - B (p i y)| ≤ cost K e i y := by
      have ht := ih y f hf hf'
      rw [integral_map (hp 0).aemeasurable hf.aestronglyMeasurable] at ht
      exact ht
    have h₁ := hs i x B hB hB'
    rw [integral_map (hp i).aemeasurable hB.aestronglyMeasurable] at h₁
    have hu := unit_integrable (K i x) hA ha
    have hv := unit_integrable (f := fun y => B (p i y)) (K i x) (hB.comp (hp i)) (fun y => hB' (p i y))
    have h₂ : |(∫ y, A y ∂K i x) - ∫ y, B (p i y) ∂K i x| ≤ ∫ y, cost K e i y ∂K i x := by
      rw [← integral_sub hu hv]
      exact abs_integral_le_integral_abs.trans
        (integral_mono (hu.sub hv).abs (cost_integrable K e he hb i _) h₀)
    rw [integral_map (hp 0).aemeasurable hf.aestronglyMeasurable, chain, chain, cost,
      Kernel.integral_comp (unit_integrable (f := fun z => f (p 0 z)) _ (hf.comp (hp 0)) (fun z => hf' (p 0 z))),
      Kernel.integral_comp (unit_integrable _ hf hf')]
    exact (abs_sub_le _ (∫ y, B (p i y) ∂K i x) _).trans (add_le_add h₂ h₁)

section
variable {A : Type*} [MeasurableSpace A] {μ ν : Measure A} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {δ : ℝ}

/-- Simultaneous control of the two means and the product pays for
a discarded covariance, including its centering terms. -/
theorem Compares.covariance (h : Compares μ ν δ) {f g : A → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hu : ∀ x, |f x| ≤ 1)
    (hv : ∀ x, |g x| ≤ 1) :
    |((∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)) -
      ((∫ x, f x * g x ∂ν) - (∫ x, f x ∂ν) * (∫ x, g x ∂ν))| ≤ 3 * δ := by
  have ht := h (fun x => f x * g x) (hf.mul hg) (fun x => by
    rw [abs_mul]
    exact mul_le_one₀ (hu x) (abs_nonneg _) (hv x))
  have hs : ∀ a b c d u v : ℝ, |u-v| ≤ δ → |a-c| ≤ δ → |b-d| ≤ δ →
      |a| ≤ 1 → |d| ≤ 1 → |(u-a*b)-(v-c*d)| ≤ 3*δ := by
    intro a b c d u v huv hac hbd ha hd
    rw [show (u-a*b)-(v-c*d) = (u-v) - (a*(b-d) + (a-c)*d) by ring]
    have h₁ := mul_le_mul_of_nonneg_right ha (abs_nonneg (b-d))
    have h₂ := mul_le_mul_of_nonneg_left hd (abs_nonneg (a-c))
    refine (abs_sub _ _).trans ?_
    have h₃ := abs_add_le (a*(b-d)) ((a-c)*d)
    rw [abs_mul, abs_mul] at h₃
    linarith
  exact hs _ _ _ _ _ _ ht (h f hf hu) (h g hg hv) (unit_integral _ hu) (unit_integral _ hv)

end

section

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
  (P : Kernel A B) (Q : Kernel A A) [IsMarkovKernel P] [IsMarkovKernel Q]

/-- Replace a local signed approximation by the average of the original
law under a resampling of the hidden variables. The test functional
need not itself be positive or normalized. -/
theorem resample_compares {r : A → ℝ} {M : ℝ} (hr : Measurable r)
    (hb : ∀ x, |r x| ≤ M) (o : A → C) (approx : (B → ℝ) → C → ℝ)
    (h : ∀ x f, Measurable f → (∀ y, |f y| ≤ 1) →
      |(∫ y, f y ∂P x) - approx f (o x)| ≤ r x)
    (x : A) (ho : ∀ᵐ z ∂Q x, o z = o x) :
    Compares (P x) ((P ∘ₖ Q) x) (min 2 (r x + ∫ z, r z ∂Q x)) := by
  intro f hf hu
  refine le_min ?_ ?_
  · refine (abs_sub _ _).trans ?_
    linarith [unit_integral (P x) hu, unit_integral ((P ∘ₖ Q) x) hu]
  rw [Kernel.integral_comp (unit_integrable _ hf hu)]
  refine (abs_sub_le _ (approx f (o x)) _).trans (add_le_add (h x f hf hu) ?_)
  let F (z : A) := ∫ y, f y ∂P z
  have hi : Integrable F (Q x) := unit_integrable _ hf.stronglyMeasurable.integral_kernel.measurable
    (fun z => unit_integral _ hu)
  have hir : Integrable r (Q x) := Integrable.of_bound hr.aestronglyMeasurable M
    (.of_forall fun z => by simpa using hb z)
  have hc := integrable_const (μ := Q x) (approx f (o x))
  have hs : |∫ z, F z - approx f (o x) ∂Q x| ≤ ∫ z, r z ∂Q x := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae (hi.sub hc).abs hir ?_)
    filter_upwards [ho] with z hz
    change |(∫ y, f y ∂P z) - approx f (o x)| ≤ r z
    rw [← hz]
    exact h z f hf hu
  rw [integral_sub hi hc, integral_const, probReal_univ, one_smul, abs_sub_comm] at hs
  exact hs

omit [IsMarkovKernel Q] in
/-- Under stationary resampling the price of this replacement is at
most twice the expected error of the signed approximation. -/
theorem expected_resample {r : A → ℝ} {μ : Measure A} [IsProbabilityMeasure μ]
    (hq : Q ∘ₘ μ = μ) (hr : Integrable r μ) :
    (∫ x, min 2 (r x + ∫ z, r z ∂Q x) ∂μ) ≤ 2 * ∫ z, r z ∂μ := by
  have hm : Integrable r (Q ∘ₘ μ) := by rwa [hq]
  rw [Measure.comp_eq_comp_const_apply] at hm
  have hu := hm.integral_comp
  rw [Kernel.const_apply] at hu
  have hl := (integrable_const (μ := μ) (2 : ℝ)).inf (hr.add hu)
  refine (integral_mono hl (hr.add hu) (fun x => min_le_right _ _)).trans ?_
  change (∫ x, r x + (∫ z, r z ∂Q x) ∂μ) ≤ _
  rw [integral_add hr hu, integrate_step hq hr, two_mul]

end

section
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ ν : Measure A}
  {μ' ν' : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] {δ δ' : ℝ}

/-- The error adds for independent posterior copies with fixed common data. -/
theorem Compares.prod (h : Compares μ ν δ) (h' : Compares μ' ν' δ') :
    Compares (μ.prod μ') (ν.prod ν') (δ + δ') := by
  intro f hf hu
  rw [integral_prod f (unit_integrable _ hf hu), integral_prod f (unit_integrable _ hf hu)]
  let F (x : A) := ∫ y, f (x,y) ∂μ'
  let G (x : A) := ∫ y, f (x,y) ∂ν'
  have hf₁ : Measurable F := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hf₂ : Measurable G := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hb₁ (x : A) : |F x| ≤ 1 := unit_integral μ' (fun y => hu (x,y))
  have hb₂ (x : A) : |G x| ≤ 1 := unit_integral ν' (fun y => hu (x,y))
  refine (abs_sub_le _ (∫ x, F x ∂ν) _).trans (add_le_add (h F hf₁ hb₁) ?_)
  change |(∫ x, F x ∂ν) - ∫ x, G x ∂ν| ≤ δ'
  rw [← integral_sub (unit_integrable ν hf₁ hb₁) (unit_integrable ν hf₂ hb₂)]
  have he : ∀ᵐ x ∂ν, ‖F x - G x‖ ≤ δ' := by
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    exact h' (fun y => f (x,y)) (hf.comp (measurable_const.prodMk measurable_id)) (fun y => hu (x,y))
  simpa using norm_integral_le_of_norm_le_const he

end

end Mettapedia.ProbabilityTheory.PosteriorIteration
