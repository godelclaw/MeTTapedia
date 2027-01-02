import Mettapedia.Combinatorics.PolymerGas.CoverChart
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Smooth cutoffs of exponential increments

An independent uniform variable for each label implements a cutoff
on the increment, including when several labels read the same sites.
The auxiliary coordinate belongs to an existing read site. Its
threshold can depend on the original noise.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Finset Mettapedia.Analysis
open scoped Classical unitInterval

namespace Mettapedia.Combinatorics.PolymerGas.Packet

variable {V X H : Type*} [Fintype V] [Fintype X] [MeasurableSpace H]

/-- Pull one auxiliary coordinate per label from its chosen site.
Coinciding sites use different coordinates. -/
theorem select_coordinates (a : V → X) (ν : Measure H) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun w : X → V → H => fun i => w (a i) i)
      (Measure.pi fun _ : X => Measure.pi fun _ : V => ν)
      (Measure.pi fun _ : V => ν) := by
  have he : Measurable (fun w : X → V → H => fun i => w (a i) i) := by fun_prop
  refine ⟨he,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply he (MeasurableSet.univ_pi hs)]
  have heq : (fun w : X → V → H => fun i => w (a i) i) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun x => Set.univ.pi fun i => if x = a i then s i else Set.univ) := by
    ext w
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies]
    constructor
    · intro h x i
      split_ifs with hx
      · exact hx.symm ▸ h i
      exact Set.mem_univ _
    · intro h i
      simpa using h (a i) i
  rw [heq, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [prod_comm]
  apply prod_congr rfl
  intro i _
  simp [apply_ite ν]

variable (a : V → X) (ν : Measure H) [IsProbabilityMeasure ν]

/-- Every label draws its own uniform at one site already in its
support. Unused site coordinates are integrated out. -/
theorem split_noise :
    MeasurePreserving
      (fun w : X → H × (V → I) => ((fun x => (w x).1), fun i => (w (a i)).2 i))
      (Measure.pi fun _ : X => ν.prod (Measure.pi fun _ : V => (volume : Measure I)))
      ((Measure.pi fun _ : X => ν).prod (Measure.pi fun _ : V => (volume : Measure I))) :=
  ((MeasurePreserving.id (Measure.pi fun _ : X => ν)).prod
    (select_coordinates a (volume : Measure I))).comp
      (measurePreserving_arrowProdEquivProdArrow H (V → I) X
        (fun _ => ν) (fun _ => Measure.pi fun _ : V => volume))

def switch (c : I) (v : ℝ) (u : I) := if u < c then v else 0

theorem integral_switch (c : I) (v : ℝ) :
    (∫ u, switch c v u) = (c:ℝ) * v := by
  have he : switch c v = (Set.Iio c).indicator (fun _ => v) := by
    ext; simp [Set.indicator,switch]
  rw [he, integral_indicator_const _ measurableSet_Iio, smul_eq_mul, measureReal_def]
  simp [c.property.1]

theorem exp_switch (c : I) (v : ℝ) (u : I) :
    Real.exp (switch c v u) = 1 + switch c (Real.exp v - 1) u := by
  unfold switch
  split <;> simp

theorem integral_exp_switch (c : I) (v : ℝ) :
    (∫ u, Real.exp (switch c v u)) = 1 + (c:ℝ) * (Real.exp v - 1) := by
  have hi : Integrable (switch c (Real.exp v - 1)) volume := by
    rw [show switch c (Real.exp v - 1) = (Set.Iio c).indicator (fun _ => Real.exp v - 1) by
      ext; simp [Set.indicator,switch]]
    exact
      (integrable_const (μ := (volume : Measure I)) (Real.exp v - 1)).indicator
        (measurableSet_Iio (a := c))
  simp_rw [exp_switch]
  rw [integral_add (integrable_const _) hi, integral_switch]
  simp

theorem measurable_switch {W : Type*} [MeasurableSpace W] {c u : W → I} {v : W → ℝ}
    (hc : Measurable c) (hv : Measurable v) (hu : Measurable u) :
    Measurable fun w => switch (c w) (v w) (u w) :=
  Measurable.ite (measurableSet_lt hu hc) hv measurable_const

def gated (c : V → (X → H) → I) (f : V → (X → H) → ℝ)
    (i : V) (w : X → H × (V → I)) : ℝ :=
  switch (c i (fun x => (w x).1)) (f i (fun x => (w x).1)) ((w (a i)).2 i)


private theorem integrate_noise (G : (X → H) × (V → I) → ℝ)
    (hG : Measurable G) {K : ℝ} (hb : ∀ w, ‖G w‖ ≤ K) :
    (∫ w : X → H × (V → I), G ((fun x => (w x).1), fun i => (w (a i)).2 i)
        ∂Measure.pi fun _ : X => ν.prod (Measure.pi fun _ : V => (volume : Measure I))) =
      ∫ x, ∫ u, G (x,u) ∂Measure.pi (fun _ : V => (volume : Measure I))
        ∂Measure.pi fun _ : X => ν := by
  have ht := split_noise a ν
  refine (integral_map ht.measurable.aemeasurable hG.aestronglyMeasurable).symm.trans ?_
  rw [ht.map_eq]
  exact integral_prod G (Integrable.of_bound hG.aestronglyMeasurable K (ae_of_all _ hb))

variable (c : V → (X → H) → I) (f : V → (X → H) → ℝ)
    (hc : ∀ i, Measurable (c i)) (hf : ∀ i, Measurable (f i))
    {m : V → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hb : ∀ i w, 0 < (c i w : ℝ) → |f i w| ≤ m i)

include hm hb in
omit [Fintype V] [Fintype X] [MeasurableSpace H] in
theorem switch_bound (i : V) (w : X → H) (u : I) :
    |switch (c i w) (f i w) u| ≤ m i := by
  unfold switch
  split_ifs with h
  · exact hb i w (u.property.1.trans_lt h)
  simpa using hm i

include hc hf in
omit [Fintype V] [Fintype X] in
theorem gated_measurable (i : V) : Measurable (gated a c f i) := by
  have h : Measurable (fun w : X → H × (V → I) => fun x => (w x).1) := by fun_prop
  exact measurable_switch ((hc i).comp h) ((hf i).comp h)
    ((measurable_pi_apply i).comp (measurable_pi_apply (a i)).snd)

omit [Fintype V] [Fintype X] [MeasurableSpace H] in
theorem gated_local (Y : V → Finset X) (ha : ∀ i, a i ∈ Y i)
    (h : ∀ i w v, (∀ x ∈ Y i, w x = v x) → c i w = c i v ∧ f i w = f i v)
    (i : V) (w v : X → H × (V → I)) (he : ∀ x ∈ Y i, w x = v x) :
    gated a c f i w = gated a c f i v := by
  obtain ⟨hc',hf'⟩ := h i (fun x => (w x).1) (fun x => (v x).1)
    (fun x hx => congrArg Prod.fst (he x hx))
  unfold gated
  rw [hc',hf',he _ (ha _)]

include hc hf hm hb

theorem gated_exponential :
    (∫ w : X → H × (V → I), Real.exp (∑ i, gated a c f i w)
        ∂Measure.pi fun _ : X => ν.prod (Measure.pi fun _ : V => (volume : Measure I))) =
      ∫ x, ∏ i, (1 + (c i x : ℝ) * (Real.exp (f i x) - 1)) ∂Measure.pi fun _ : X => ν := by
  let G := fun w : (X → H) × (V → I) =>
    Real.exp (∑ i, switch (c i w.1) (f i w.1) (w.2 i))
  have hg : Measurable G := (Finset.measurable_sum _ fun i _ =>
    measurable_switch ((hc i).comp measurable_fst) ((hf i).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)).exp
  have h (w) : ‖G w‖ ≤ Real.exp (∑ i, m i) := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (sum_le_sum fun i _ =>
      (le_abs_self _).trans (switch_bound c f hm hb i _ _))
  refine (integrate_noise a ν G hg h).trans (integral_congr_ae (ae_of_all _ ?_))
  intro x
  simp only [G,Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun i u => Real.exp (switch (c i x) (f i x) u))]
  simp only [integral_exp_switch]


theorem gated_product (S : Finset V) :
    (∫ w : X → H × (V → I), ∏ i ∈ S, gated a c f i w
        ∂Measure.pi fun _ : X => ν.prod (Measure.pi fun _ : V => (volume : Measure I))) =
      ∫ x, ∏ i ∈ S, ((c i x : ℝ) * f i x) ∂Measure.pi fun _ : X => ν := by
  let G := fun w : (X → H) × (V → I) =>
    ∏ i ∈ S, switch (c i w.1) (f i w.1) (w.2 i)
  have hg : Measurable G := Finset.measurable_prod _ fun i _ =>
    measurable_switch ((hc i).comp measurable_fst) ((hf i).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)
  have h (w) : ‖G w‖ ≤ ∏ i ∈ S, m i := by
    unfold G
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => switch_bound c f hm hb i _ _)
  refine (integrate_noise a ν G hg h).trans (integral_congr_ae (ae_of_all _ ?_))
  intro x
  let F (i : V) (u : I) := if i ∈ S then switch (c i x) (f i x) u else 1
  have he (u) : G (x,u) = ∏ i, F i (u i) := by
    simp [F,G]
  simp_rw [he,integral_fintype_prod_eq_prod (f := F)]
  have he' (i) : (∫ u, F i u) = if i ∈ S then (c i x : ℝ) * f i x else 1 := by
    by_cases h : i ∈ S
    · simpa only [F,h,ite_true] using integral_switch (c i x) (f i x)
    simp [F,h]
  simp [he']

theorem gated_mean (i : V) :
    (∫ w : X → H × (V → I), gated a c f i w
        ∂Measure.pi fun _ : X => ν.prod (Measure.pi fun _ : V => (volume : Measure I))) =
      ∫ x, (c i x : ℝ) * f i x ∂Measure.pi fun _ : X => ν := by
  simpa only [prod_singleton] using gated_product a ν c f hc hf hm hb {i}

omit hm in
/-- All joint increments agree with the original cutoffs, including
their dependence on the common variables x. -/
theorem gated_increments (S : Finset V) :
    (∫ w : X → H × (V → I), ∏ i ∈ S, (Real.exp (gated a c f i w) - 1)
        ∂Measure.pi fun _ : X => ν.prod (Measure.pi fun _ : V => (volume : Measure I))) =
      ∫ x, ∏ i ∈ S, ((c i x : ℝ) * (Real.exp (f i x) - 1)) ∂Measure.pi fun _ : X => ν := by
  let g (i w) := Real.exp (f i w) - 1
  have hg (i w) (h : 0 < (c i w : ℝ)) : |g i w| ≤ Real.exp (m i) + 1 := by
    unfold g
    apply (abs_sub _ _).trans
    rw [abs_of_pos (Real.exp_pos _),abs_one]
    exact add_le_add_left (Real.exp_le_exp.mpr ((le_abs_self _).trans (hb i w h))) _
  have he (i w) : Real.exp (gated a c f i w) - 1 = gated a c g i w := by
    simp [gated,g,exp_switch]
  simp_rw [he]
  exact gated_product a ν c g hc (fun i => (hf i).exp.sub measurable_const)
    (fun i => by positivity) hg S

omit hc hf hm hb

/-- If the switch is independent of the retained parameters, no
derivative of a threshold indicator is needed. The input estimate
need only hold where the smooth cutoff is positive. -/
theorem switch_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {R C : ℝ} {x : E} (p u : I) (g : E → ℝ) (hC : 0 ≤ C)
    (h : 0 < (p:ℝ) → ContDiffAt ℝ n g x ∧ taylorSize n R g x ≤ C) :
    ContDiffAt ℝ n (fun y => switch p (g y) u) x ∧
      taylorSize n R (fun y => switch p (g y) u) x ≤ C := by
  by_cases hu : u < p
  · simpa only [switch,hu,ite_true] using h (u.property.1.trans_lt hu)
  simp only [switch,hu,ite_false]
  exact ⟨contDiffAt_const,by simpa [taylorSize,taylorCost,iteratedFDeriv_fun_zero] using hC⟩

end Mettapedia.Combinatorics.PolymerGas.Packet
