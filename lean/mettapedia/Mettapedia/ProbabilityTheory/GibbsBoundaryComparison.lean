import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Finset.Update
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Comparing boundary conditions by one-coordinate resampling

A nonnegative vector d dominates the boundary error plus the influence
matrix applied to d. It bounds the difference of expectations under the
two laws, with each coordinate charged its own Lipschitz constant.
Updating a coordinate of largest Lipschitz constant gives an explicit
decay rate for the remaining oscillation. The argument uses stationarity
and one-site expectation inequalities, without constructing couplings.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Finset Filter Topology

namespace Mettapedia.ProbabilityTheory.GibbsBoundaryComparison

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace E]

/-- A continuous cost for changing one coordinate. No triangle inequality is needed. -/
structure Cost (E : Type*) [TopologicalSpace E] where
  value : E → E → ℝ
  self : ∀ x, value x x = 0
  continuous : ∀ y, Continuous (fun x => value x y)

variable {D : Cost E}

/-- Global form of separate coordinate Lipschitz bounds. -/
def Controls (D : Cost E) (l : ι → ℝ) (F : (ι → E) → ℝ) : Prop :=
  ∀ x y, |F x - F y| ≤ ∑ j, l j * D.value (x j) (y j)

variable {l : ι → ℝ} {F : (ι → E) → ℝ}

omit [DecidableEq ι] in
lemma Controls.continuous (hf : Controls D l F) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun y : ι → E => ∑ j, l j * D.value (y j) (x j)) :=
    continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((D.continuous _).comp (continuous_apply _))
  apply squeeze_zero (fun y => dist_nonneg) (fun y => (Real.dist_eq _ _).le.trans (hf y x))
  simpa [D.self] using hc.tendsto x

lemma Controls.section_bound (hf : Controls D l F) (i : ι) (x : ι → E) (u v : E) :
    |F (Function.update x i u) - F (Function.update x i v)| ≤ l i * D.value u v := by
  refine (hf _ _).trans_eq ?_
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj, D.self]
  · simp

/-- Coordinate influence after one update at i. -/
def propagate (B : ι → ι → ℝ) (l : ι → ℝ) (i j : ι) :=
  (if j = i then 0 else l j) + l i * B i j

variable {B : ι → ι → ℝ} {b d : ι → ℝ}

omit [Fintype ι] in
lemma propagate_nonneg (hB : ∀ i j, 0 ≤ B i j) (hl : ∀ i, 0 ≤ l i) (i j : ι) :
    0 ≤ propagate B l i j := by
  unfold propagate
  exact add_nonneg (by split <;> simp [hl]) (mul_nonneg (hl _) (hB _ _))

lemma propagate_sum (B : ι → ι → ℝ) (l d : ι → ℝ) (i : ι) :
    ∑ j, propagate B l i j * d j =
      (∑ j, l j * d j) - l i * d i + l i * ∑ j, B i j * d j := by
  have hh (j : ι) : propagate B l i j * d j =
      l j * d j - (if j = i then l j * d j else 0) + l i * (B i j * d j) := by
    unfold propagate
    split <;> ring
  simp_rw [hh]
  rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _), mul_sum]

variable [MeasurableSpace E]

/-- Update using the one-site conditional distributions. -/
def resample (P : ι → (ι → E) → Measure E) (i : ι) (F : (ι → E) → ℝ) (x : ι → E) :=
  ∫ u, F (Function.update x i u) ∂P i x

/-- Comparison of one-site laws tested only against Lipschitz functions. -/
def Influence (D : Cost E) (P : ι → (ι → E) → Measure E) (B : ι → ι → ℝ) : Prop :=
  ∀ i x y, ∀ {a : ℝ}, 0 ≤ a → ∀ f : E → ℝ,
    (∀ u v, |f u - f v| ≤ a * D.value u v) →
    |(∫ u, f u ∂P i x) - ∫ u, f u ∂P i y| ≤ a * ∑ j, B i j * D.value (x j) (y j)

/-- Discrepancy of two specifications at the same interior. -/
def LocalError (D : Cost E) (P Q : ι → (ι → E) → Measure E) (b : ι → ℝ) : Prop :=
  ∀ i x, ∀ {a : ℝ}, 0 ≤ a → ∀ f : E → ℝ,
    (∀ u v, |f u - f v| ≤ a * D.value u v) →
    |(∫ u, f u ∂P i x) - ∫ u, f u ∂Q i x| ≤ a * b i

variable [BorelSpace E] [CompactSpace E] [SecondCountableTopology E] {P Q : ι → (ι → E) → Measure E}
  {μ ν : Measure (ι → E)}

private lemma average_bound {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {f g : Ω → ℝ} (hf : Integrable f ρ) (hg : Integrable g ρ)
    {C : ℝ} (hb : ∀ x, |f x-g x| ≤ C) :
    |(∫ x, f x ∂ρ) - ∫ x, g x ∂ρ| ≤ C := by
  rw [← integral_sub hf hg]
  have h : ∀ᵐ x ∂ρ, ‖f x - g x‖ ≤ C := ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact hb x
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const h

variable [∀ i x, IsProbabilityMeasure (P i x)]

omit [SecondCountableTopology E] in
lemma Influence.update (hP : Influence D P B) (hf : Controls D l F) (hl : ∀ i, 0 ≤ l i) (i : ι) :
    Controls D (propagate B l i) (resample P i F) := by
  intro x y
  let v (z : ι → E) := fun u => F (Function.update z i u)
  have hc (z : ι → E) : Continuous (v z) :=
    hf.continuous.comp ((continuous_update (A := fun _ : ι => E) i).comp ((continuous_const (y := z)).prodMk continuous_id))
  have hi (z : ι → E) : Integrable (v z) (P i x) :=
    (hc z).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ha : |(∫ u, v x u ∂P i x) - ∫ u, v y u ∂P i x| ≤
      ∑ j, (if j = i then 0 else l j) * D.value (x j) (y j) := by
    apply average_bound (hi x) (hi y)
    intro u
    refine (hf (Function.update x i u) (Function.update y i u)).trans_eq ?_
    apply sum_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [hj, D.self]
    · simp [hj]
  have hb := hP i x y (hl i) (v y) (hf.section_bound i y)
  unfold resample
  change |(∫ u, v x u ∂P i x) - ∫ u, v y u ∂P i y| ≤ _
  refine (abs_sub_le _ (∫ u, v y u ∂P i x) _).trans ((add_le_add ha hb).trans_eq ?_)
  simp only [propagate, add_mul, sum_add_distrib, mul_sum, mul_assoc]

/-- Preservation of the joint law under each single-site update. -/
def Stationary (μ : Measure (ι → E)) (P : ι → (ι → E) → Measure E) : Prop :=
  ∀ i F, Continuous F →
    Integrable (resample P i F) μ ∧ (∫ x, resample P i F x ∂μ) = ∫ x, F x ∂μ

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [DecidableEq ι] in
private lemma Controls.integrable (hf : Controls D l F) :
    Integrable F μ :=
  hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [DecidableEq ι] in
private lemma initial {R : ℝ} (hd : ∀ i, 0 ≤ d i) (hR : ∀ x y : E, D.value x y ≤ R)
    (hf : Controls D l F) (hl : ∀ i, 0 ≤ l i) :
    |(∫ x, F x ∂μ) - ∫ x, F x ∂ν| ≤ (∑ j, l j * d j) + R * ∑ j, l j := by
  have hh (x : ι → E) : |F x - ∫ y, F y ∂ν| ≤ R * ∑ i, l i := by
    have := average_bound (ρ := ν) (integrable_const (F x)) hf.integrable
      (C := R * ∑ i, l i) fun y => (hf x y).trans (by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        rw [mul_comm R]
        exact mul_le_mul_of_nonneg_left (hR _ _) (hl i))
    simpa using this
  have := average_bound (hf.integrable (μ := μ)) (integrable_const _) hh
  simp only [integral_const,probReal_univ,one_smul] at this
  exact this.trans (le_add_of_nonneg_left (sum_nonneg fun i _ => mul_nonneg (hl i) (hd i)))

omit [IsProbabilityMeasure μ] in
private lemma comparison_step (hP : Influence D P B) (hQ : LocalError D P Q b)
    (hm : Stationary μ P) (hn : Stationary ν Q)
    (hB : ∀ i j, 0 ≤ B i j)
    (hd : ∀ i, b i + ∑ j, B i j * d j ≤ d i)
    {c : ℝ} (hc : ∀ (l : ι → ℝ) (F : (ι → E) → ℝ),
      Controls D l F → (∀ i, 0 ≤ l i) → |(∫ x, F x ∂μ) - ∫ x, F x ∂ν| ≤
        (∑ j, l j * d j) + c * ∑ j, l j)
    (hf : Controls D l F) (hl : ∀ i, 0 ≤ l i) (i : ι) :
    |(∫ x, F x ∂μ) - ∫ x, F x ∂ν| ≤ (∑ j, l j * d j) + c * ∑ j, propagate B l i j := by
  have hm' := hm i F hf.continuous
  have hn' := hn i F hf.continuous
  have hu := hP.update hf hl i
  have hv := propagate_nonneg hB hl i
  have hb := average_bound (hu.integrable (μ := ν)) hn'.1 (C := l i * b i)
    (fun x => hQ i x (hl i) (fun u => F (Function.update x i u)) (hf.section_bound i x))
  rw [← hm'.2, ← hn'.2]
  refine (abs_sub_le _ (∫ x, resample P i F x ∂ν) _).trans
    ((add_le_add (hc _ _ hu hv) hb).trans ?_)
  rw [propagate_sum]
  linarith only [mul_le_mul_of_nonneg_left (hd i) (hl i)]

/-- A supersolution of the boundary inequalities controls differences of
expectations on any finite product with compact coordinates and bounded
continuous cost. The row bound applies to the free coordinates. -/
theorem comparison [Nonempty ι] (hP : Influence D P B) (hQ : LocalError D P Q b)
    (hm : Stationary μ P) (hn : Stationary ν Q)
    (hB : ∀ i j, 0 ≤ B i j) {κ : ℝ} (hk : 0 ≤ κ) (hk' : κ < 1)
    (hrow : ∀ i, ∑ j, B i j ≤ κ)
    (hd : ∀ i, 0 ≤ d i) (hs : ∀ i, b i + ∑ j, B i j * d j ≤ d i)
    {R : ℝ} (hR : 0 ≤ R) (hdiam : ∀ x y : E, D.value x y ≤ R)
    (hf : Controls D l F) (hl : ∀ i, 0 ≤ l i) :
    |(∫ x, F x ∂μ) - ∫ x, F x ∂ν| ≤ ∑ j, l j * d j := by
  let m := (Fintype.card ι : ℝ)
  have hm1 : 1 ≤ m := by
    unfold m
    exact_mod_cast Fintype.card_pos (α := ι)
  have hm0 : 0 < m := by linarith
  let q := 1 - (1-κ)/m
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_iff₀ hm0).mpr (by linarith))
  have hq' : q < 1 := sub_lt_self _ (div_pos (by linarith) hm0)
  have hc (n : ℕ) (l : ι → ℝ) (F : (ι → E) → ℝ) (hf : Controls D l F)
      (hl : ∀ i, 0 ≤ l i) :
      |(∫ x, F x ∂μ) - ∫ x, F x ∂ν| ≤ (∑ j, l j * d j) + (R * q^n) * ∑ j, l j := by
    induction n generalizing l F with
    | zero => simpa using initial (μ := μ) (ν := ν) hd hdiam hf hl
    | succ n ih =>
      obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ l univ_nonempty
      have hh : ∑ j, l j ≤ m * l i := by
        simpa [m] using sum_le_sum (s := univ) (f := l) (g := fun _ => l i) hi
      have hg : (∑ j, propagate B l i j) ≤ q * ∑ j, l j := by
        have h₀ := propagate_sum B l (fun _ => 1) i
        simp only [mul_one] at h₀
        rw [h₀]
        have h₁ : (1-κ)/m * (∑ j, l j) ≤ (1-κ)*l i := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hm0]
          simpa only [mul_assoc, mul_comm m] using mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hk'.le)
        unfold q
        linarith only [h₁, mul_le_mul_of_nonneg_left (hrow i) (hl i)]
      refine (comparison_step hP hQ hm hn hB hs ih hf hl i).trans ?_
      rw [pow_succ, ← mul_assoc R, mul_assoc (R * q^n) q]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by positivity))
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul R).mul_const (∑ j, l j)
  have ht' := ht.const_add (∑ j, l j * d j)
  simp only [mul_zero, zero_mul, add_zero] at ht'
  exact ge_of_tendsto ht' (Eventually.of_forall fun n => hc n l F hf hl)

/-- If influence only moves one layer at a time, the effect of the boundary
decays with distance to the first possible disagreement. The distances may
underestimate the number of required steps. -/
theorem layers [Nonempty ι] (hP : Influence D P B) (hQ : LocalError D P Q b)
    (hm : Stationary μ P) (hn : Stationary ν Q)
    (hB : ∀ i j, 0 ≤ B i j) (hb : ∀ i, 0 ≤ b i)
    {κ R : ℝ} (hk : 0 ≤ κ) (hk' : κ < 1)
    (hR : 0 < R) (hdiam : ∀ x y, D.value x y ≤ R)
    (hrow : ∀ i, b i + R * ∑ j, B i j ≤ R * κ)
    (r : ι → ℕ) (hnear : ∀ i j, B i j ≠ 0 → r i ≤ r j + 1)
    (hsource : ∀ i, b i ≠ 0 → r i ≤ 1)
    (hf : Controls D l F) (hl : ∀ i, 0 ≤ l i) :
    |(∫ x, F x ∂μ) - ∫ x, F x ∂ν| ≤ ∑ j, l j * (R * κ ^ r j) := by
  refine comparison hP hQ hm hn hB hk hk' ?_ (fun _ => by positivity) ?_ hR.le hdiam hf hl
  · intro i
    exact (mul_le_mul_iff_right₀ hR).mp (by linarith only [hrow i, hb i])
  intro i
  have ht : b i = b i * κ^(r i-1) := by
    by_cases hz : b i = 0
    · simp [hz]
    · rw [Nat.sub_eq_zero_of_le (hsource i hz), pow_zero, mul_one]
  calc
    _ ≤ b i * κ^(r i-1) + ∑ j, B i j * (R * κ^(r i-1)) := by
      refine add_le_add ht.le (sum_le_sum fun j _ => ?_)
      by_cases hz : B i j = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hk hk'.le (Nat.sub_le_iff_le_add.mpr (hnear i j hz))) hR.le)
        (hB _ _)
    _ = (b i + R * ∑ j, B i j) * κ^(r i-1) := by rw [← sum_mul]; ring
    _ ≤ R * κ * κ^(r i-1) :=
      mul_le_mul_of_nonneg_right (hrow i) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hk hk'.le (by omega)) hR.le

section Event
variable {X : Type*} [TopologicalSpace X] [NormalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (α γ : Measure X) [IsProbabilityMeasure α] [IsProbabilityMeasure γ]
    [α.WeaklyRegular] [γ.WeaklyRegular] {c : ℝ}

private theorem event_upper
    (h : ∀ g : C(X, ℝ), (∀ x, |g x| ≤ 1/2) → (∫ x, g x ∂α) - ∫ x, g x ∂γ ≤ c)
    {s : Set X} (hs : MeasurableSet s) : α.real s - γ.real s ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : ENNReal.ofReal (ε/2) ≠ 0 := by positivity
  obtain ⟨K, hKs, hK, hα⟩ := hs.exists_isClosed_lt_add (measure_ne_top α s) hd
  obtain ⟨U, hsU, hU, hγ⟩ := s.exists_isOpen_le_add γ hd
  obtain ⟨g, hgU, hgK, hg⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl hK
    (Set.disjoint_left.mpr fun _ hu hk => hu (hsU (hKs hk)))
  have hb (μ : Measure X) [IsProbabilityMeasure μ] : Integrable g μ :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlo : α.real K ≤ ∫ x, g x ∂α := by
    rw [← integral_indicator_one hK.measurableSet]
    refine integral_mono ((integrable_const _).indicator hK.measurableSet) (hb α) fun x => ?_
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, hgK hx]
    · rw [Set.indicator_of_notMem hx]
      exact (hg x).1
  have hhi : (∫ x, g x ∂γ) ≤ γ.real U := by
    rw [← integral_indicator_one hU.measurableSet]
    refine integral_mono (hb γ) ((integrable_const _).indicator hU.measurableSet) fun x => ?_
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      exact (hg x).2
    · rw [Set.indicator_of_notMem hx, hgU hx]
      exact le_rfl
  have hmid := h ⟨fun x => g x - 1/2, by fun_prop⟩ (fun x => by
    change |g x - 1/2| ≤ _
    exact abs_le.mpr ⟨by linarith [(hg x).1], by linarith [(hg x).2]⟩)
  simp only [ContinuousMap.coe_mk, integral_sub (hb α) (integrable_const _),
    integral_sub (hb γ) (integrable_const _), integral_const, probReal_univ, one_smul] at hmid
  have hl := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hα.le
  have hu := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hγ
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at hl hu
  unfold Measure.real at *
  linarith only [hl, hu, hlo, hhi, hmid]

/-- A common error bound for centered continuous tests transfers to every
measurable event with no loss in the constant. -/
theorem event_of_continuous
    (h : ∀ g : C(X, ℝ), (∀ x, |g x| ≤ 1/2) → |(∫ x, g x ∂α) - ∫ x, g x ∂γ| ≤ c)
    {s : Set X} (hs : MeasurableSet s) : |α.real s - γ.real s| ≤ c := by
  apply abs_le'.mpr
  exact ⟨event_upper α γ (fun g hg => (abs_le.mp (h g hg)).2) hs,
    by rw [neg_sub]; exact event_upper γ α (fun g hg => by
      rw [← neg_sub]; exact (abs_le'.mp (h g hg)).2) hs⟩

end Event

end Mettapedia.ProbabilityTheory.GibbsBoundaryComparison
