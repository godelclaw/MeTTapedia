import Mettapedia.ProbabilityTheory.PosteriorIteration
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Removing a displacement in comparison of rare events

Suppose probabilities can be compared after allowing a small displacement of
the test set. Integrating a test over a ball gives an exact comparison with
the integral over a slightly larger ball. Local translation bounds on the
two laws then give a relative bound for the original test. The additive
error from the displaced comparison is paid once, independently of dimension.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Metric Set Filter

namespace Mettapedia.ProbabilityTheory.DisplacementComparison

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {R : X → Y → Prop} {A δ : ℝ}

/-- The target set contains every point related to a point of the source set. -/
def OnSets (R : X → Y → Prop) (μ : Measure X) (ν : Measure Y) (A δ : ℝ) : Prop :=
  ∀ s t, MeasurableSet s → MeasurableSet t → (∀ x ∈ s, ∀ y, R x y → y ∈ t) →
    μ.real s ≤ A * ν.real t + δ

private lemma level_integrable [IsFiniteMeasure μ] (f : X → ℝ) (M : ℝ) :
    IntegrableOn (fun t => μ.real {x | t ≤ f x}) (Ioc 0 M) := by
  have hm : Antitone (fun t => μ.real {x | t ≤ f x}) :=
    fun _ _ h => measureReal_mono (fun _ hx => le_trans h hx)
  apply Integrable.of_bound hm.measurable.aestronglyMeasurable (μ.real univ)
  refine .of_forall fun t => ?_
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

theorem OnSets.integral [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : OnSets R μ ν A δ) (hA : 0 ≤ A) {f : X → ℝ} {g : Y → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : Measurable f) (hg : Measurable g)
    (fn : ∀ x, 0 ≤ f x) (gn : ∀ y, 0 ≤ g y)
    (fb : ∀ x, f x ≤ M) (gi : Integrable g ν)
    (hle : ∀ x y, R x y → f x ≤ g y) :
    (∫ x, f x ∂μ) ≤ A * (∫ y, g y ∂ν) + M * δ := by
  let k := fun y => min (g y) M
  have hk : Measurable k := hg.min measurable_const
  have kn : ∀ y, 0 ≤ k y := fun y => le_min (gn y) hM
  have fi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable M
    (.of_forall fun x => (Real.norm_of_nonneg (fn x)).trans_le (fb x))
  have ki : Integrable k ν := Integrable.of_bound hk.aestronglyMeasurable M
    (.of_forall fun y => (Real.norm_of_nonneg (kn y)).trans_le (min_le_right _ _))
  refine le_trans ?_ (add_le_add_left
    (mul_le_mul_of_nonneg_left (integral_mono ki gi fun _ => min_le_left _ _) hA) _)
  rw [fi.integral_eq_integral_Ioc_meas_le (.of_forall fn) (.of_forall fb),
    ki.integral_eq_integral_Ioc_meas_le (M := M) (.of_forall kn)
      (.of_forall fun _ => min_le_right _ _)]
  have he : (∫ _ : ℝ in Ioc 0 M, δ) = M * δ := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hM]
  rw [← he, ← integral_const_mul,
    ← integral_add ((level_integrable (μ := ν) k M).const_mul _) (integrable_const δ)]
  apply integral_mono (level_integrable f M)
    (((level_integrable (μ := ν) k M).const_mul _).add (integrable_const δ))
  intro t
  exact H _ _ (measurableSet_le measurable_const hf) (measurableSet_le measurable_const hk)
    (fun x hx y hxy => le_min (le_trans hx (hle x y hxy)) (le_trans hx (fb x)))

section Transition

open _root_.ProbabilityTheory

variable {X' Y' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    {K : Kernel X X'} {L : Kernel Y Y'} [IsMarkovKernel K] [IsMarkovKernel L]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma event_integral {s : Set X'} (hs : MeasurableSet s) :
    (∫ x, (K x).real s ∂μ) = (K ∘ₘ μ).real s := by
  let f := s.indicator (fun _ => (1 : ℝ))
  have hi : Integrable f (K ∘ₘ μ) := (integrable_const _).indicator hs
  have he := PosteriorIteration.integrate_step (K := K) (μ := μ) rfl hi
  simpa only [f, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one] using he

/-- Chain two comparisons. Each exceptional input is costed under its own
marginal, allowing the two error terms to be interchanged in the reverse
direction. Relations may involve only a projection of each state. -/
theorem OnSets.step {R' : X' → Y' → Prop} {B : ℝ} {e : X → ℝ} {d : Y → ℝ}
    (H : OnSets R μ ν A δ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (em : Measurable e) (ei : Integrable e μ) (en : ∀ x, 0 ≤ e x)
    (dm : Measurable d) (di : Integrable d ν) (dn : ∀ y, 0 ≤ d y)
    (h : ∀ x y, R x y → OnSets R' (K x) (L y) B (e x + d y)) :
    OnSets R' (K ∘ₘ μ) (L ∘ₘ ν) (A * B)
      (δ + (∫ x, e x ∂μ) + A * (∫ y, d y ∂ν)) := by
  intro s t hs ht hst
  let p := fun x => (K x).real s
  let q := fun y => (L y).real t
  let f := fun x => max (p x - e x) 0
  let g := fun y => B * q y + d y
  have pm : Measurable p := (K.measurable_coe hs).ennreal_toReal
  have qm : Measurable q := (L.measurable_coe ht).ennreal_toReal
  have pn : ∀ x, 0 ≤ p x := fun _ => measureReal_nonneg
  have qn : ∀ y, 0 ≤ q y := fun _ => measureReal_nonneg
  have pu : ∀ x, p x ≤ 1 := fun x => (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have qu : ∀ y, q y ≤ 1 := fun y => (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have pi : Integrable p μ := Integrable.of_bound pm.aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_of_nonneg (pn x)).trans_le (pu x))
  have qi : Integrable q ν := Integrable.of_bound qm.aestronglyMeasurable 1
    (.of_forall fun y => (Real.norm_of_nonneg (qn y)).trans_le (qu y))
  have fm : Measurable f := (pm.sub em).max measurable_const
  have gm : Measurable g := (measurable_const.mul qm).add dm
  have fn : ∀ x, 0 ≤ f x := fun _ => le_max_right _ _
  have gn : ∀ y, 0 ≤ g y := fun y => add_nonneg (mul_nonneg hB (qn y)) (dn y)
  have fb : ∀ x, f x ≤ 1 := fun x => max_le ((sub_le_self _ (en x)).trans (pu x)) zero_le_one
  have fi : Integrable f μ := Integrable.of_bound fm.aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_of_nonneg (fn x)).trans_le (fb x))
  have gi : Integrable g ν := (qi.const_mul B).add di
  have hi := H.integral hA zero_le_one fm gm fn gn fb gi (by
    intro x y hxy
    apply max_le _ (gn y)
    have h₀ : p x ≤ B * q y + (e x + d y) := h x y hxy _ _ hs ht hst
    unfold g
    linarith)
  have hj := integral_mono (pi.sub ei) fi (fun x => le_max_left (p x - e x) 0)
  simp only [Pi.sub_apply, integral_sub pi ei] at hj
  unfold g at hi
  rw [integral_add (qi.const_mul B) di, integral_const_mul] at hi
  rw [← event_integral (μ := μ) (K := K) hs, ← event_integral (μ := ν) (K := L) ht]
  change (∫ x, p x ∂μ) ≤ A * B * (∫ y, q y ∂ν) + _
  linarith only [hi, hj]

end Transition

section Smoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (m : Measure E) [m.IsAddHaarMeasure] {f : E → ℝ}

/-- The ball integral before dividing by its volume. -/
def smooth (r : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ u in closedBall 0 r, f (x + u) ∂m

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem smooth_eq (f : E → ℝ) (r : ℝ) (x : E) :
    smooth m r f x = ∫ y in closedBall x r, f y ∂m := by
  have he : (fun y => x + y) ⁻¹' closedBall x r = closedBall 0 r := by
    ext y
    simp [mem_closedBall, dist_eq_norm]
  unfold smooth
  rw [← he]
  exact (measurePreserving_add_left m x).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding f _

variable (hf : Measurable f) (fn : ∀ x, 0 ≤ f x) (fb : ∀ x, f x ≤ 1)

include hf fn fb

omit [BorelSpace E] in
private lemma unit_box (r : ℝ) (x : E) : IntegrableOn f (closedBall x r) m := by
  have : IsFiniteMeasure (m.restrict (closedBall x r)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  exact Integrable.of_bound hf.aestronglyMeasurable 1
    (.of_forall fun y => (Real.norm_of_nonneg (fn y)).trans_le (fb y))

theorem smooth_mono {r ε : ℝ} {x y : E} (h : dist x y ≤ ε) :
    smooth m r f x ≤ smooth m (r + ε) f y := by
  rw [smooth_eq, smooth_eq]
  exact setIntegral_mono_set (unit_box m hf fn fb _ _) (.of_forall fn)
    (.of_forall fun _ hz => closedBall_subset_closedBall' (add_le_add_right h r) hz)

private lemma smooth_data (μ : Measure E) [IsFiniteMeasure μ] (r : ℝ) :
    Measurable (smooth m r f) ∧ (∀ x, smooth m r f x ≤ m.real (closedBall 0 r)) ∧
    Integrable (smooth m r f) μ ∧
    IntegrableOn (fun u => ∫ x, f (x+u) ∂μ) (closedBall 0 r) m ∧
    (∫ x, smooth m r f x ∂μ) = ∫ u in closedBall 0 r, ∫ x, f (x+u) ∂μ ∂m := by
  let B : Set E := closedBall 0 r
  have : IsFiniteMeasure (m.restrict B) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hm : StronglyMeasurable (Function.uncurry (fun x u => f (x+u))) :=
    (hf.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
  have hi : Integrable (Function.uncurry (fun x u => f (x+u))) (μ.prod (m.restrict B)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (.of_forall fun z => (Real.norm_of_nonneg (fn _)).trans_le (fb _))
  refine ⟨(hm.integral_prod_right (ν := m.restrict B)).measurable, ?_,
    hi.integral_prod_left, hi.integral_prod_right, integral_integral_swap hi⟩
  intro x
  have h := integral_mono_of_nonneg (μ := m.restrict B) (f := fun u => f (x+u))
    (.of_forall fun _ => fn _) (integrable_const (1 : ℝ)) (.of_forall fun _ => fb _)
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  exact h


include m in
/-- Convert comparison on enlarged sets into a bound for one arbitrary test.
The translation estimates are one-sided, on balls of different radii.
They need only hold after integrating against the original laws. -/
theorem remove_displacement {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {r ε low high : ℝ} (hr : 0 < r) (he : 0 ≤ ε) (hA : 0 ≤ A)
    (H : OnSets (fun x y => dist x y ≤ ε) μ ν A δ)
    (hl : ∀ u, ‖u‖ ≤ r → low ≤ ∫ x, f (x+u) ∂μ)
    (hu : ∀ u, ‖u‖ ≤ r+ε → (∫ x, f (x+u) ∂ν) ≤ high) :
    low ≤ A * (1 + ε/r) ^ Module.finrank ℝ E * high + δ := by
  obtain ⟨hm,hb,_,hi,h⟩ := smooth_data m hf fn fb μ r
  obtain ⟨hm',_,hi',hj,h'⟩ := smooth_data m hf fn fb ν (r+ε)
  have hc := H.integral hA measureReal_nonneg hm hm'
    (fun x => integral_nonneg fun _ => fn _) (fun y => integral_nonneg fun _ => fn _)
    hb hi' (fun x y hxy => smooth_mono m hf fn fb hxy)
  rw [h, h'] at hc
  have ha := setIntegral_mono_on (integrableOn_const (C := low)
    (isCompact_closedBall _ _).measure_lt_top.ne) hi measurableSet_closedBall
    fun u h => hl u (mem_closedBall_zero_iff.mp h)
  have hz := setIntegral_mono_on hj (integrableOn_const (C := high)
    (isCompact_closedBall _ _).measure_lt_top.ne) measurableSet_closedBall
    fun u h => hu u (mem_closedBall_zero_iff.mp h)
  rw [setIntegral_const, smul_eq_mul] at ha hz
  have hv : 0 < m.real (closedBall 0 r) := ENNReal.toReal_pos
    (measure_closedBall_pos m _ hr).ne' (isCompact_closedBall _ _).measure_lt_top.ne
  have hvol : m.real (closedBall 0 (r+ε)) =
      (1 + ε/r) ^ Module.finrank ℝ E * m.real (closedBall 0 r) := by
    rw [m.addHaar_real_closedBall' _ (by positivity), m.addHaar_real_closedBall' _ hr.le,
      ← mul_assoc, ← mul_pow, add_mul, one_mul, div_mul_cancel₀ _ hr.ne']
  rw [hvol] at hz
  apply le_of_mul_le_mul_left _ hv
  refine ha.trans (hc.trans ?_)
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hz hA) _).trans_eq ?_
  ring

end Smoothing

end Mettapedia.ProbabilityTheory.DisplacementComparison
