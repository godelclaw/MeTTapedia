import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.FieldSimp

/-!
# One-sided Hellinger bounds for adaptive experiments

Two experiments may use different transitions depending on the entire record so
far. The distance between their final laws is controlled by conditional losses
averaged under just the first experiment. The proof uses the harmonic mean of
the prefix densities. It allows singular parts in either law.

Compare Foster, Han, Qian and Rakhlin, *Online Estimation via Offline Estimation*
(2024), Lemma F.2. Here the constant is four for a sequence with measurable
densities relative to common reference kernels.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace Mettapedia.ProbabilityTheory.HellingerHistory

/-- Twice the loss of affinity after integration of two probability densities. -/
def distSq (a b : ℝ) : ℝ := (Real.sqrt a - Real.sqrt b) ^ 2

/-- Half the harmonic mean. Use its continuous extension at the origin. -/
def overlap (a b : ℝ) : ℝ := a * b / (a + b)

lemma overlap_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ overlap a b := by unfold overlap; positivity

lemma overlap_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    overlap a b ≤ a := by
  rcases ha.eq_or_lt with h | h
  · simp [overlap, ← h]
  exact (div_le_iff₀ (by linarith : 0 < a + b)).mpr (by nlinarith [sq_nonneg a])

lemma distSq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    distSq a b ≤ a + b - 4 * overlap a b := by
  suffices 2 * overlap a b ≤ Real.sqrt a * Real.sqrt b by
    unfold distSq
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, this]
  rcases ha.eq_or_lt with h | h
  · simp [overlap, ← h]
  unfold overlap
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < a + b)]
  have h₁ : 2 * (Real.sqrt a * Real.sqrt b) ≤ a + b := by
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb,
      sq_nonneg (Real.sqrt a - Real.sqrt b)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ Real.sqrt a * Real.sqrt b)
  rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← sq, mul_pow, Real.sq_sqrt ha,
    Real.sq_sqrt hb] at h₂
  exact h₂

/-- A scalar minorant for the next overlap. The left side averages to
the current overlap when both next densities integrate to one. -/
lemma split {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a * b / (a + b) ^ 2 * (b * u + a * v) ≤
      overlap (a * u) (b * v) + a * distSq u v := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (overlap_le ha hb) (show 0 ≤ distSq u v from sq_nonneg _)))
  rcases ha.eq_or_lt with h | ha'
  · simp [← h, overlap]
  rcases hb.eq_or_lt with h | hb'
  · simp [← h, overlap]
  by_cases h : a * u + b * v = 0
  · have u0 : u = 0 := by nlinarith only [h, mul_nonneg hb hv, hu, ha']
    have v0 : v = 0 := by nlinarith only [h, mul_nonneg ha hu, hv, hb']
    simp [u0, v0, overlap, distSq]
  have hpos : 0 < a * u + b * v := lt_of_le_of_ne (by positivity) (Ne.symm h)
  let t := Real.sqrt u * Real.sqrt v
  have ht : t ^ 2 = u * v := by simp [t, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hd : distSq u v = u + v - 2 * t := by
    unfold distSq t
    nlinarith only [Real.sq_sqrt hu, Real.sq_sqrt hv]
  rw [hd]
  apply sub_nonneg.mp
  refine le_trans (show 0 ≤ a * b * ((a + b) * t - (a * u + b * v)) ^ 2 /
    ((a + b) ^ 2 * (a * u + b * v)) by
    positivity) (le_of_eq ?_)
  unfold overlap
  have hab : 0 < a + b := by positivity
  field_simp
  ring_nf
  rw [ht]
  ring

universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {κ : Kernel X Y}

/-- A density relative to any common dominating measure. -/
structure Density (μ : Measure X) where
  val : X → ℝ
  measurable : Measurable val
  nonneg : ∀ x, 0 ≤ val x
  mass : ∫ x, val x ∂μ = 1

/-- A transition density with respect to a reference kernel which can
itself depend on the entire record. -/
structure Row (κ : Kernel X Y) where
  val : X × Y → ℝ
  measurable : Measurable val
  nonneg : ∀ x y, 0 ≤ val (x, y)
  mass : ∀ x, ∫ y, val (x, y) ∂κ x = 1

lemma Density.integrable (p : Density μ) : Integrable p.val μ := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans p.mass)

def Row.atRecord (f : Row κ) (x : X) : Density (κ x) where
  val y := f.val (x, y)
  measurable := f.measurable.comp (measurable_const.prodMk measurable_id)
  nonneg := f.nonneg x
  mass := f.mass x

/-- Squared Hellinger distance in the normalization without the factor one half. -/
def sqH (p q : Density μ) := ∫ x, distSq (p.val x) (q.val x) ∂μ

def common (p q : Density μ) := ∫ x, overlap (p.val x) (q.val x) ∂μ

private lemma int_overlap {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x) (h : Integrable f μ) :
    Integrable (fun x => overlap (f x) (g x)) μ := by
  refine h.mono' ((hf.mul hg).div (hf.add hg)).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (overlap_nonneg (nf x) (ng x))]
  exact overlap_le (nf x) (ng x)

private lemma int_dist (p q : Density μ) :
    Integrable (fun x => distSq (p.val x) (q.val x)) μ := by
  refine (p.integrable.add q.integrable).mono'
    (((p.measurable.sqrt.sub q.measurable.sqrt).pow_const 2).aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ distSq _ _ from sq_nonneg _)]
  exact (distSq_le (p.nonneg x) (q.nonneg x)).trans (sub_le_self _
    (mul_nonneg (by norm_num) (overlap_nonneg (p.nonneg x) (q.nonneg x))))

lemma sqH_le (p q : Density μ) : sqH p q ≤ 2 - 4 * common p q := by
  have h := int_overlap p.measurable q.measurable p.nonneg q.nonneg p.integrable
  refine (integral_mono (int_dist p q) ((p.integrable.add q.integrable).sub (h.const_mul 4))
    (fun x => distSq_le (p.nonneg x) (q.nonneg x))).trans_eq ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (p.integrable.add q.integrable) (h.const_mul 4),
    show (∫ x, (p.val + q.val) x ∂μ) = _ from integral_add p.integrable q.integrable,
    integral_const_mul, p.mass, q.mass]
  unfold common
  ring

lemma common_self (p : Density μ) : common p p = 1 / 2 := by
  have h (x : X) : overlap (p.val x) (p.val x) = p.val x / 2 := by
    rcases (p.nonneg x).eq_or_lt with hz | hp
    · simp [← hz, overlap]
    unfold overlap
    have := add_pos hp hp
    field_simp
    ring
  unfold common
  simp_rw [h]
  rw [integral_div, p.mass]

lemma sqH_nonneg (p q : Density μ) : 0 ≤ sqH p q :=
  integral_nonneg fun _ => sq_nonneg _

lemma sqH_le_two (p q : Density μ) : sqH p q ≤ 2 :=
  (sqH_le p q).trans (sub_le_self _ (mul_nonneg (by norm_num)
    (integral_nonneg fun x => overlap_nonneg (p.nonneg x) (q.nonneg x))))

lemma row_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : Density μ) :
    overlap a b ≤
      (∫ y, overlap (a * p.val y) (b * q.val y) ∂μ) + a * sqH p q := by
  have ih := int_overlap (measurable_const.mul p.measurable)
    (measurable_const.mul q.measurable) (fun y => mul_nonneg ha (p.nonneg y))
    (fun y => mul_nonneg hb (q.nonneg y)) (p.integrable.const_mul a)
  simp only [Pi.mul_apply] at ih
  have ik := (int_dist p q).const_mul a
  unfold sqH
  rw [← integral_const_mul, ← integral_add ih ik]
  have h := (p.integrable.const_mul b).add (q.integrable.const_mul a)
  refine le_trans (le_of_eq ?_) (integral_mono (h.const_mul (a * b / (a + b) ^ 2)) (ih.add ik)
    (fun y => split ha hb (p.nonneg y) (q.nonneg y)))
  rw [integral_const_mul, Pi.add_def,
    integral_add (p.integrable.const_mul b) (q.integrable.const_mul a),
    integral_const_mul, integral_const_mul, p.mass, q.mass]
  rcases (add_nonneg ha hb).eq_or_lt with hz | hpos
  · simp [overlap, ← hz]
  unfold overlap
  field_simp
  ring

variable [SFinite μ] [IsSFiniteKernel κ]

private lemma joint_int (p : Density μ) (k : Row κ) :
    Integrable (fun z => p.val z.1 * k.val z) (μ ⊗ₘ κ) := by
  rw [Measure.integrable_compProd_iff (f := fun z => p.val z.1 * k.val z)
    ((p.measurable.comp measurable_fst).mul k.measurable).aestronglyMeasurable]
  refine ⟨.of_forall fun x => (k.atRecord x).integrable.const_mul (p.val x), ?_⟩
  simp_rw [Real.norm_of_nonneg (mul_nonneg (p.nonneg _) (k.nonneg _ _)),
    integral_const_mul, k.mass, mul_one]
  exact p.integrable

/-- Adjoin the observation to the history. -/
def extend (p : Density μ) (k : Row κ) : Density (μ ⊗ₘ κ) where
  val z := p.val z.1 * k.val z
  measurable := (p.measurable.comp measurable_fst).mul k.measurable
  nonneg z := mul_nonneg (p.nonneg _) (k.nonneg _ _)
  mass := by
    rw [Measure.integral_compProd (joint_int p k)]
    simp_rw [integral_const_mul, k.mass, mul_one]
    exact p.mass

/-- Cost of one observation under just the first prefix law. -/
def cost (p : Density μ) (f g : Row κ) :=
  ∫ x, p.val x * sqH (f.atRecord x) (g.atRecord x) ∂μ

omit [SFinite μ] in
lemma cost_integrable (p : Density μ) (f g : Row κ) :
    Integrable (fun x => p.val x * sqH (f.atRecord x) (g.atRecord x)) μ := by
  have hm : StronglyMeasurable (fun z => distSq (f.val z) (g.val z)) :=
    ((f.measurable.sqrt.sub g.measurable.sqrt).pow_const 2).stronglyMeasurable
  refine (p.integrable.mul_const 2).mono'
    (p.measurable.stronglyMeasurable.mul
      (hm.integral_kernel_prod_right' (κ := κ))).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (p.nonneg _) (sqH_nonneg _ _))]
  exact mul_le_mul_of_nonneg_left (sqH_le_two _ _) (p.nonneg x)

/-- The expected loss of harmonic overlap is bounded by the cost of the new row. -/
theorem extend_bound (p q : Density μ) (f g : Row κ) :
    common p q ≤ common (extend p f) (extend q g) + cost p f g := by
  let P := extend p f
  let Q := extend q g
  let H := fun z => overlap (P.val z) (Q.val z)
  have ih : Integrable H (μ ⊗ₘ κ) :=
    int_overlap P.measurable Q.measurable P.nonneg Q.nonneg P.integrable
  have hn (z) : 0 ≤ H z := overlap_nonneg (P.nonneg z) (Q.nonneg z)
  have hi : Integrable (fun x => ∫ y, H (x, y) ∂κ x) μ := by
    have h := ((Measure.integrable_compProd_iff ih.aestronglyMeasurable).mp ih).2
    simpa only [Real.norm_of_nonneg (hn _)] using h
  change _ ≤ (∫ z, H z ∂μ ⊗ₘ κ) + _
  unfold cost
  rw [Measure.integral_compProd ih, ← integral_add hi (cost_integrable p f g)]
  exact integral_mono (int_overlap p.measurable q.measurable p.nonneg q.nonneg p.integrable)
    (hi.add (cost_integrable p f g)) fun x =>
      row_bound (p.nonneg x) (q.nonneg x) (f.atRecord x) (g.atRecord x)

/-- Two experiments started at the same law, with the sum of the one-sided
conditional costs. The observation space and reference kernel can vary at
each step. The record includes all preceding observations. -/
inductive History : ∀ {Ω : Type u} [MeasurableSpace Ω] {ν : Measure Ω},
    Density ν → Density ν → ℝ → Prop where
  | start {Ω : Type u} [MeasurableSpace Ω] {ν : Measure Ω} (p : Density ν) :
      History p p 0
  | step {Ω Y : Type u} [MeasurableSpace Ω] [MeasurableSpace Y]
      {ν : Measure Ω} [SFinite ν] {k : Kernel Ω Y} [IsSFiniteKernel k]
      {p q : Density ν} {r : ℝ} (h : History p q r) (f g : Row k) :
      History (extend p f) (extend q g) (r + cost p f g)

omit [SFinite μ] in
lemma History.overlap_bound {p q : Density μ} {r : ℝ} (h : History p q r) :
    1 / 2 ≤ common p q + r := by
  induction h with
  | start p => rw [common_self, add_zero]
  | @step _ _ _ _ _ _ _ _ p q _ _ f g ih =>
    linarith only [ih, extend_bound p q f g]

omit [SFinite μ] in
/-- One-sided chain bound for squared Hellinger distance. -/
theorem History.bound {p q : Density μ} {r : ℝ} (h : History p q r) :
    sqH p q ≤ 4 * r := by
  linarith only [h.overlap_bound, sqH_le p q]

/-- The gap to the tangent bound is a square. -/
private lemma tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    2 * t * (a - b) - t ^ 2 * (a + b) ≤ a + b - 4 * overlap a b := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have h₁ := show a = 0 by linarith
    have h₂ := show b = 0 by linarith
    simp [h₁, h₂, overlap]
  unfold overlap
  rw [← mul_div_assoc, le_sub_comm, div_le_iff₀ h]
  linarith only [sq_nonneg ((a - b) - t * (a + b))]

omit [SFinite μ] in
lemma common_region (p q : Density μ) (s : Set X) (t : ℝ) :
    2 * t * ((∫ x in s, p.val x ∂μ) - ∫ x in s, q.val x ∂μ) -
      t ^ 2 * ((∫ x in s, p.val x ∂μ) + ∫ x in s, q.val x ∂μ) ≤
      ((∫ x in s, p.val x ∂μ) + ∫ x in s, q.val x ∂μ) -
        4 * ∫ x in s, overlap (p.val x) (q.val x) ∂μ := by
  have hp := p.integrable.integrableOn (s := s)
  have hq := q.integrable.integrableOn (s := s)
  have h := (int_overlap p.measurable q.measurable p.nonneg q.nonneg
    p.integrable).integrableOn (s := s)
  have hm : Integrable (fun x => p.val x - q.val x) (μ.restrict s) := hp.sub hq
  have ha : Integrable (fun x => p.val x + q.val x) (μ.restrict s) := hp.add hq
  rw [← integral_sub hp hq, ← integral_add hp hq, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hm.const_mul _) (ha.const_mul _),
    ← integral_sub ha (h.const_mul _)]
  exact integral_mono ((hm.const_mul _).sub (ha.const_mul _))
    (ha.sub (h.const_mul _)) (fun x => tangent (p.nonneg x) (q.nonneg x) t)

omit [SFinite μ] in
lemma History.partition {p q : Density μ} {r : ℝ} (h : History p q r)
    {s : Set X} (hs : MeasurableSet s) (u v : ℝ) :
    let a := ∫ x in s, p.val x ∂μ
    let b := ∫ x in s, q.val x ∂μ
    2 * (u - v) * (a - b) - u ^ 2 * (a + b) - v ^ 2 * (2 - a - b) ≤ 4 * r := by
  dsimp only
  have hc := int_overlap p.measurable q.measurable p.nonneg q.nonneg p.integrable
  have hj := h.overlap_bound
  unfold common at hj
  rw [← integral_add_compl hs hc] at hj
  have hp := (integral_add_compl hs p.integrable).trans p.mass
  have hq := (integral_add_compl hs q.integrable).trans q.mass
  have h₁ := common_region p q s u
  have h₂ := common_region p q sᶜ v
  rw [show (∫ x in sᶜ, p.val x ∂μ) = 1 - ∫ x in s, p.val x ∂μ by linarith only [hp],
    show (∫ x in sᶜ, q.val x ∂μ) = 1 - ∫ x in s, q.val x ∂μ by linarith only [hq]] at h₂
  linarith only [h₁, h₂, hj]

omit [SFinite μ] in
/-- Uniform in the event chosen using the full record. -/
theorem History.event {p q : Density μ} {r : ℝ} (h : History p q r)
    {s : Set X} (hs : MeasurableSet s) :
    ((∫ x in s, p.val x ∂μ) - ∫ x in s, q.val x ∂μ) ^ 2 ≤ 2 * r := by
  let t := (∫ x in s, p.val x ∂μ) - ∫ x in s, q.val x ∂μ
  have he := h.partition hs t (-t)
  unfold t at he
  linarith only [he]

omit [SFinite μ] in
/-- A linear bound on the probability of a rare event under the second law. -/
theorem History.rare {p q : Density μ} {r : ℝ} (h : History p q r)
    {s : Set X} (hs : MeasurableSet s) :
    (∫ x in s, q.val x ∂μ) ≤ 3 * (∫ x in s, p.val x ∂μ) + 4 * r := by
  linarith only [h.partition hs (-1) 0]

end Mettapedia.ProbabilityTheory.HellingerHistory
