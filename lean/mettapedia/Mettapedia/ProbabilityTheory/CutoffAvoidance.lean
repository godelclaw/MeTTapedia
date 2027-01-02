/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Normalization with local good cutoffs

A one-mark estimate under arbitrary cutoffs outside its neighborhood
controls the normalization when nearby cutoffs are imposed as well.
The proof is the finite avoidance induction for the lopsided local lemma,
applied directly to continuous cutoff weights taking values in [0,1].
The two-copy expansion also permits summing shared cutoff labels before
normalization.
-/

open MeasureTheory
open scoped BigOperators

set_option autoImplicit false

namespace Mettapedia.ProbabilityTheory.CutoffAvoidance

section LabelScores

open Finset
open scoped Classical
noncomputable section

/-- Fisher information of a binary label of probability `p` and velocity `d`.
At a deterministic label the continuous cutoff velocity is zero. -/
def bernoulliFisher (p d : ℝ) : ℝ := d ^ 2 / (p * (1 - p))

theorem bernoulliFisher_nonneg {p d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ bernoulliFisher p d :=
  div_nonneg (sq_nonneg _) (mul_nonneg hp (sub_nonneg.mpr hp'))

/-- Coarsening two independent labels to their conjunction can only reduce
the information in the direction in which their probabilities move. -/
theorem bernoulliFisher_mul_le {a b x y : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hx : a = 1 → x = 0) (hy : b = 1 → y = 0) :
    bernoulliFisher (a * b) (x * b + a * y) ≤
      bernoulliFisher a x + bernoulliFisher b y := by
  by_cases ha0 : a = 0
  · simpa [ha0, bernoulliFisher] using bernoulliFisher_nonneg (d := y) hb hb'
  by_cases hb0 : b = 0
  · simpa [hb0, bernoulliFisher] using bernoulliFisher_nonneg (d := x) ha ha'
  by_cases ha1 : a = 1
  · simp [ha1, hx ha1, bernoulliFisher]
  by_cases hb1 : b = 1
  · simp [hb1, hy hb1, bernoulliFisher]
  have ha0' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb0' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have ha1' := lt_of_le_of_ne ha' ha1
  have hb1' := lt_of_le_of_ne hb' hb1
  have hpa : 0 < 1-a := sub_pos.mpr ha1'
  have hpb : 0 < 1-b := sub_pos.mpr hb1'
  have hpab : 0 < 1-a*b := sub_pos.mpr (mul_lt_one_of_nonneg_of_lt_one_right ha' hb hb1')
  have hsq : 0 ≤ a*b*((1-b)*x-(1-a)*y)^2 := by positivity
  have hr : 0 ≤ (1-a)*(1-b)*(b*x^2*(1-b)+a*y^2*(1-a)) := by positivity
  have h : (x*b+a*y)^2*((1-a)*(1-b)) ≤ (1-a*b)*(b*x^2*(1-b)+a*y^2*(1-a)) := by
    linear_combination hsq + hr
  calc
    bernoulliFisher (a*b) (x*b+a*y) =
        ((x*b+a*y)^2*((1-a)*(1-b))) / (a*b*(1-a*b)*((1-a)*(1-b))) := by
      unfold bernoulliFisher
      field_simp
    _ ≤ ((1-a*b)*(b*x^2*(1-b)+a*y^2*(1-a))) / (a*b*(1-a*b)*((1-a)*(1-b))) :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = bernoulliFisher a x + bernoulliFisher b y := by
      unfold bernoulliFisher
      field_simp

private theorem deriv_eq_zero_of_probability_one {f : ℝ → ℝ} {t : ℝ}
    (h : ∀ u, f u ≤ 1) (ht : f t = 1) : deriv f t = 0 := by
  have hm : IsMaxOn f Set.univ t := fun u _ => ht ▸ h u
  have hl : IsLocalMax f t := hm.isLocalMax (by simp)
  exact hl.deriv_eq_zero

/-- The good-cell score is the score of the conjunction of independent
face labels, with the original product of good probabilities. -/
theorem bernoulliFisher_finsetProd_le {I : Type*} (s : Finset I) (f : I → ℝ → ℝ)
    (h₀ : ∀ i t, 0 ≤ f i t) (h₁ : ∀ i t, f i t ≤ 1) (t : ℝ)
    (hf : ∀ i, DifferentiableAt ℝ (f i) t) :
    bernoulliFisher (∏ i ∈ s, f i t) (deriv (fun u => ∏ i ∈ s, f i u) t) ≤
      ∑ i ∈ s, bernoulliFisher (f i t) (deriv (f i) t) := by
  induction s using Finset.induction_on with
  | empty => simp [bernoulliFisher]
  | insert i s hi ih =>
    let p : ℝ → ℝ := fun u => ∏ j ∈ s, f j u
    have hp (u : ℝ) : 0 ≤ p u := Finset.prod_nonneg (fun j _ => h₀ j u)
    have hp' (u : ℝ) : p u ≤ 1 := Finset.prod_le_one₀ (fun j _ => h₀ j u) (fun j _ => h₁ j u)
    have hd : DifferentiableAt ℝ p t := DifferentiableAt.fun_finsetProd (fun j _ => hf j)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    change bernoulliFisher (f i t * p t) (deriv (f i * p) t) ≤ _
    rw [deriv_mul (hf i) hd]
    exact (bernoulliFisher_mul_le (h₀ i t) (h₁ i t) (hp t) (hp' t)
      (deriv_eq_zero_of_probability_one (h₁ i)) (deriv_eq_zero_of_probability_one hp')).trans
      (add_le_add_right ih _)

/-- The probability of exactly the bad labels in `B` on the finite set `s`. -/
def cutoffLabelWeight {I : Type*} (s B : Finset I) (g : I → ℝ) : ℝ :=
  ∏ i ∈ s, if i ∈ B then 1 - g i else g i

/-- The sum of the individual binary scores on a fixed label set.
Only its values on the positive support contribute to moments. -/
def cutoffLabelScore {I : Type*} (s B : Finset I) (g d : I → ℝ) : ℝ :=
  ∑ i ∈ s, if i ∈ B then -(d i) / (1 - g i) else d i / g i

private theorem bernoulliFisher_moments (g d : ℝ) (hd : g = 0 ∨ g = 1 → d = 0) :
    (1-g)*(-d/(1-g)) + g*(d/g) = 0 ∧
      (1-g)*(-d/(1-g))^2 + g*(d/g)^2 = bernoulliFisher g d := by
  by_cases h₀ : g = 0
  · simp [bernoulliFisher, h₀, hd (.inl h₀)]
  by_cases h₁ : g = 1
  · simp [bernoulliFisher, h₁, hd (.inr h₁)]
  have hg : 1 - g ≠ 0 := sub_ne_zero.mpr (Ne.symm h₁)
  constructor
  · field_simp
    ring
  · unfold bernoulliFisher
    field_simp
    ring

/-- Summing the original independent cutoff labels gives total mass one,
mean score zero and the sum of the single-label information terms. -/
theorem cutoffLabelScore_moments {I : Type*} (s : Finset I) (g d : I → ℝ)
    (hd : ∀ i, g i = 0 ∨ g i = 1 → d i = 0) :
    (∑ B ∈ s.powerset, cutoffLabelWeight s B g) = 1 ∧
    (∑ B ∈ s.powerset, cutoffLabelWeight s B g * cutoffLabelScore s B g d) = 0 ∧
    (∑ B ∈ s.powerset, cutoffLabelWeight s B g * cutoffLabelScore s B g d ^ 2) =
      ∑ i ∈ s, bernoulliFisher (g i) (d i) := by
  induction s using Finset.induction_on with
  | empty => simp [cutoffLabelWeight, cutoffLabelScore]
  | insert i s hi ih =>
    obtain ⟨hm, hmean, hsq⟩ := ih
    let a := 1 - g i
    let b := g i
    let x := -(d i) / a
    let y := d i / b
    have hsum : a + b = 1 := by dsimp [a, b]; ring
    obtain ⟨hcent, hvar⟩ := bernoulliFisher_moments (g i) (d i) (hd i)
    change a * x + b * y = 0 at hcent
    change a * x ^ 2 + b * y ^ 2 = bernoulliFisher (g i) (d i) at hvar
    have hw (B : Finset I) (hB : B ∈ s.powerset) :
        cutoffLabelWeight (insert i s) (insert i B) g = a * cutoffLabelWeight s B g ∧
        cutoffLabelWeight (insert i s) B g = b * cutoffLabelWeight s B g := by
      have hiB : i ∉ B := fun h => hi (mem_powerset.mp hB h)
      constructor
      · simp only [cutoffLabelWeight, prod_insert hi, mem_insert_self, ite_true]
        congr 1
        apply prod_congr rfl
        intro j hj
        simp only [mem_insert, show j ≠ i by aesop, false_or]
      · simp [cutoffLabelWeight, prod_insert hi, hiB, b]
    have hscore (B : Finset I) (hB : B ∈ s.powerset) :
        cutoffLabelScore (insert i s) (insert i B) g d = x + cutoffLabelScore s B g d ∧
        cutoffLabelScore (insert i s) B g d = y + cutoffLabelScore s B g d := by
      have hiB : i ∉ B := fun h => hi (mem_powerset.mp hB h)
      constructor
      · simp only [cutoffLabelScore, sum_insert hi, mem_insert_self, ite_true]
        congr 1
        apply sum_congr rfl
        intro j hj
        simp only [mem_insert, show j ≠ i by aesop, false_or]
      · simp [cutoffLabelScore, sum_insert hi, hiB, y, b]
    simp only [Finset.sum_powerset_insert hi, Finset.sum_insert hi]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hm, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro B hB
      rw [(hw B hB).1, (hw B hB).2]
      linear_combination cutoffLabelWeight s B g * hsum
    · rw [← hmean, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro B hB
      rw [(hw B hB).1, (hw B hB).2, (hscore B hB).1, (hscore B hB).2]
      linear_combination cutoffLabelWeight s B g * hcent +
        cutoffLabelWeight s B g * cutoffLabelScore s B g d * hsum
    · have h₀ : (∑ B ∈ s.powerset, cutoffLabelWeight s B g *
          (bernoulliFisher (g i) (d i) + cutoffLabelScore s B g d ^ 2)) =
            bernoulliFisher (g i) (d i) + ∑ j ∈ s, bernoulliFisher (g j) (d j) := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hm, one_mul, hsq]
      rw [← h₀, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro B hB
      rw [(hw B hB).1, (hw B hB).2, (hscore B hB).1, (hscore B hB).2]
      linear_combination cutoffLabelWeight s B g * hvar +
        2 * cutoffLabelWeight s B g * cutoffLabelScore s B g d * hcent +
        cutoffLabelWeight s B g * cutoffLabelScore s B g d ^ 2 * hsum

/-- The product rule identifies the actual cutoff response with the mass
times the label score, including at a zero of the sector mass. -/
theorem hasDerivAt_cutoffLabelWeight {I : Type*} (s B : Finset I)
    (f : I → ℝ → ℝ) (d : I → ℝ) (t : ℝ)
    (hf : ∀ i, HasDerivAt (f i) (d i) t)
    (hd : ∀ i, f i t = 0 ∨ f i t = 1 → d i = 0) :
    HasDerivAt (fun u => cutoffLabelWeight s B (fun i => f i u))
      (cutoffLabelWeight s B (fun i => f i t) * cutoffLabelScore s B (fun i => f i t) d) t := by
  let w (i : I) (u : ℝ) := if i ∈ B then 1 - f i u else f i u
  let v (i : I) := if i ∈ B then -(d i) / (1 - f i t) else d i / f i t
  have hw (i : I) : HasDerivAt (w i) (w i t * v i) t := by
    by_cases hB : i ∈ B
    · have h : (1-f i t) * (-(d i)/(1-f i t)) = -(d i) := by
        by_cases hi : f i t = 1
        · simp [hd i (.inr hi)]
        · field_simp [sub_ne_zero.mpr (Ne.symm hi)]
      simpa only [w, v, ite_eq_left hB, h] using (hf i).const_sub (1 : ℝ)
    · have h : f i t * (d i/f i t) = d i := by
        by_cases hi : f i t = 0
        · simp [hi, hd i (.inl hi)]
        · field_simp
      simpa only [w, v, ite_eq_right hB, h] using hf i
  have h := HasDerivAt.fun_finsetProd (u := s) (fun i _ => hw i)
  change HasDerivAt (fun u => ∏ i ∈ s, w i u) ((∏ i ∈ s, w i t) * ∑ i ∈ s, v i) t
  have heq : (∑ i ∈ s, (∏ j ∈ s.erase i, w j t) • (w i t * v i)) =
      (∏ i ∈ s, w i t) * ∑ i ∈ s, v i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [smul_eq_mul, ← mul_assoc, Finset.prod_erase_mul s (fun j => w j t) hi]
  rwa [← heq]

end

end LabelScores

/-- A change no larger than the margin to the threshold preserves the
strict lower label. -/
theorem below_threshold_iff_of_margin {x y b η : ℝ}
    (hmargin : η < |x - b|) (hmove : |x - y| ≤ η) :
    x < b ↔ y < b := by
  rw [abs_le] at hmove
  rcases lt_or_ge x b with hx | hx
  · rw [abs_of_neg (sub_neg.mpr hx)] at hmargin
    constructor <;> intro h <;> linarith [hmove.1, hmove.2]
  · rw [abs_of_nonneg (sub_nonneg.mpr hx)] at hmargin
    constructor <;> intro h <;> linarith [hmove.1, hmove.2]

/-- At least half of an interval remains available after excluding a
margin around each of finitely many cutoff values. -/
theorem volume_half_le_away_from_thresholds {ι : Type*}
    (S : Finset ι) (s : ι → ℝ) {a b η : ℝ} (hab : a ≤ b) (hη : 0 ≤ η)
    (hsize : 2 * η * (S.card : ℝ) ≤ (b - a) / 2) :
    ENNReal.ofReal ((b - a) / 2) ≤
      volume (Set.Icc a b \ ⋃ i ∈ S, Set.Icc (s i - η) (s i + η)) := by
  let B : Set ℝ := ⋃ i ∈ S, Set.Icc (s i - η) (s i + η)
  let L := ENNReal.ofReal ((b - a) / 2)
  have hB : volume B ≤ L := by
    calc
      _ ≤ ∑ i ∈ S, volume (Set.Icc (s i - η) (s i + η)) :=
        measure_biUnion_finset_le S _
      _ = ENNReal.ofReal (2 * η * (S.card : ℝ)) := by
        have hlen (i : ι) : s i + η - (s i - η) = 2 * η := by ring
        simp only [Real.volume_Icc, hlen, Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * η), ENNReal.ofReal_natCast, mul_comm]
      _ ≤ L := ENNReal.ofReal_le_ofReal hsize
  have hcover : Set.Icc a b ⊆ (Set.Icc a b \ B) ∪ B := by
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  have hL : L + L = volume (Set.Icc a b) := by
    dsimp only [L]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), Real.volume_Icc]
    congr 1
    ring
  apply (ENNReal.add_le_add_iff_right (by exact ENNReal.ofReal_ne_top : L ≠ ⊤)).mp
  rw [hL]
  exact (measure_mono hcover).trans
    ((measure_union_le _ _).trans (add_le_add_right hB _))

variable {ι X : Type*}
variable [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- The full integral of a mark times the chosen good cutoffs. The
normalization for the cutoffs alone is obtained with mark 1. -/
noncomputable def cutoffIntegral (g : ι → C(X, ℝ)) (M : C(X, ℝ)) (S : Finset ι) : ℝ :=
  ∫ x, M x * ∏ i ∈ S, g i x ∂μ

private lemma integrable_cutoff (g : ι → C(X, ℝ)) (M : C(X, ℝ)) (S : Finset ι) :
    Integrable (fun x ↦ M x * ∏ i ∈ S, g i x) μ := by
  apply Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  exact M.continuous.mul (continuous_finsetProd _ fun i _ ↦ (g i).continuous)

private lemma cutoffIntegral_antitone {g : ι → C(X, ℝ)}
    (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1)
    {M : C(X, ℝ)} (hM : ∀ x, 0 ≤ M x) :
    Antitone (cutoffIntegral μ g M) := by
  intro S T hST
  apply integral_mono (integrable_cutoff μ g M T) (integrable_cutoff μ g M S)
  intro x
  apply mul_le_mul_of_nonneg_left _ (hM x)
  exact Finset.prod_le_prod_of_subset_of_le_one₀ hST
    (fun i _ ↦ (hg i x).1) (fun i _ _ ↦ (hg i x).2)

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
private lemma cutoffIntegral_nonneg {g : ι → C(X, ℝ)}
    (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1)
    {M : C(X, ℝ)} (hM : ∀ x, 0 ≤ M x) (S : Finset ι) :
    0 ≤ cutoffIntegral μ g M S :=
  integral_nonneg fun x ↦ mul_nonneg (hM x) (Finset.prod_nonneg fun i _ ↦ (hg i x).1)

variable [DecidableEq ι]

/-- Mass carried by a set on which each selected cut is at most `b` costs
at most `(√b)^|S|` times the partition with those cuts square-rooted. -/
theorem setIntegral_le_sqrt_pow_mul_softened
    (g : ι → C(X, ℝ)) (hg : ∀ i x, 0 ≤ g i x)
    {S T : Finset ι} (hST : S ⊆ T) {E : Set X} (hE : MeasurableSet E)
    {b : ℝ} (hcut : ∀ x ∈ E, ∀ i ∈ S, g i x ≤ b) :
    (∫ x in E, ∏ i ∈ T, g i x ∂μ) ≤
      (Real.sqrt b) ^ S.card *
        ∫ x, (∏ i ∈ T \ S, g i x) * (∏ i ∈ S, Real.sqrt (g i x)) ∂μ := by
  have hT : Integrable (fun x ↦ ∏ i ∈ T, g i x) μ :=
    (continuous_finsetProd _ fun i _ ↦ (g i).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsoft : Integrable (fun x ↦ (∏ i ∈ T \ S, g i x) *
      (∏ i ∈ S, Real.sqrt (g i x))) μ :=
    ((continuous_finsetProd _ fun i _ ↦ (g i).continuous).mul
      (continuous_finsetProd _ fun i _ ↦ (g i).continuous.sqrt)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  have hnonneg (x : X) : 0 ≤ (Real.sqrt b) ^ S.card *
      ((∏ i ∈ T \ S, g i x) * (∏ i ∈ S, Real.sqrt (g i x))) :=
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (mul_nonneg (Finset.prod_nonneg fun i _ ↦ hg i x)
        (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
  refine (setIntegral_mono_on hT.integrableOn (hsoft.const_mul _).integrableOn hE ?_).trans
    (setIntegral_le_integral (hsoft.const_mul _) (Filter.Eventually.of_forall hnonneg))
  intro x hx
  rw [← Finset.prod_sdiff hST, mul_left_comm ((Real.sqrt b) ^ S.card)]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ ↦ hg i x)
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ ↦ hg i x) (fun i hi ↦ ?_)
  calc
    g i x = Real.sqrt (g i x) * Real.sqrt (g i x) := (Real.mul_self_sqrt (hg _ _)).symm
    _ ≤ Real.sqrt b * Real.sqrt (g i x) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hcut x hx i hi)) (Real.sqrt_nonneg _)

private lemma cutoffIntegral_insert_add (g : ι → C(X, ℝ)) {S : Finset ι} {i : ι}
    (hi : i ∉ S) :
    cutoffIntegral μ g 1 (insert i S) + cutoffIntegral μ g (1 - g i) S =
      cutoffIntegral μ g 1 S := by
  unfold cutoffIntegral
  rw [← integral_add (integrable_cutoff μ g 1 (insert i S))
    (integrable_cutoff μ g (1 - g i) S)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    simp only [ContinuousMap.one_apply, ContinuousMap.sub_apply, Finset.prod_insert hi]
    ring

private lemma le_of_insert_steps (Z : Finset ι → ℝ) {r : ℝ} (hr : 0 ≤ r) (T : Finset ι) :
    (∀ S ⊂ T, ∀ i ∉ S, r * Z S ≤ Z (insert i S)) →
      ∀ S ⊆ T, r ^ (T.card - S.card) * Z S ≤ Z T := by
  induction T using Finset.strongInductionOn
  case _ T ih =>
    intro hstep S hST
    by_cases hEq : S = T
    · subst S
      simp
    obtain ⟨i, hi, hSi⟩ := Finset.ssubset_iff_exists_subset_erase.mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨hST, hEq⟩)
    have hErase := Finset.erase_ssubset hi
    have hExp : T.card - S.card = ((T.erase i).card - S.card) + 1 := by
      have hCard := Finset.card_le_card hSi
      rw [Finset.card_erase_of_mem hi] at *
      have hT : 0 < T.card := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    rw [hExp, pow_succ, mul_comm (r ^ _) r, mul_assoc]
    calc
      _ ≤ r * Z (T.erase i) := mul_le_mul_of_nonneg_left
        (ih _ hErase (fun U hU ↦ hstep U (hU.trans hErase)) S hSi) hr
      _ ≤ Z T := by
        simpa only [Finset.insert_erase hi] using
          hstep _ hErase i (Finset.notMem_erase i T)

/-- Adding any finite family of good cutoffs costs at most one factor r
per cutoff, provided the bad mass at one site is at most ε times the
partition with exterior cutoffs and ε ≤ (1-r) r^D. The neighborhoods
may be directed and can depend on the parameters of the original law. -/
theorem partition_ge_of_exterior_bounds (g : ι → C(X, ℝ))
    (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1)
    (N : ι → Finset ι) (D : ℕ) (hD : ∀ i, (N i).card ≤ D)
    {r ε : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hε : ε ≤ (1 - r) * r ^ D)
    (hfar : ∀ i S, i ∉ S → Disjoint S (N i) →
      cutoffIntegral μ g (1 - g i) S ≤ ε * cutoffIntegral μ g 1 S)
    {S T : Finset ι} (hST : S ⊆ T) :
    r ^ (T.card - S.card) * cutoffIntegral μ g 1 S ≤ cutoffIntegral μ g 1 T := by
  let Z := cutoffIntegral μ g 1
  suffices hstep : ∀ T i, i ∉ T → r * Z T ≤ Z (insert i T) by
    exact le_of_insert_steps Z hr T (fun U _ ↦ hstep U) S hST
  intro U
  induction U using Finset.strongInductionOn
  case _ U ih =>
    intro i hi
    let F := U \ N i
    have hFU : F ⊆ U := Finset.sdiff_subset
    have hDisj : Disjoint F (N i) := Finset.disjoint_sdiff.symm
    have hF : r ^ (U.card - F.card) * Z F ≤ Z U :=
      le_of_insert_steps Z hr U (fun T hT ↦ ih T hT) F hFU
    have hCards : U.card - F.card ≤ D := by
      have hCard := Finset.card_sdiff_add_card_eq_card hFU
      have hNear : (U \ F).card ≤ (N i).card := Finset.card_le_card (by
        intro j hj
        by_contra h
        exact (Finset.mem_sdiff.mp hj).2
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1, h⟩))
      have hBound := hNear.trans (hD i)
      omega
    have hZF : 0 ≤ Z F := cutoffIntegral_nonneg μ hg (fun _ ↦ zero_le_one) F
    have hpow := pow_le_pow_of_le_one hr hr₁ hCards
    have hSmall : ε * Z F ≤ (1 - r) * Z U := calc
      _ ≤ ((1 - r) * r ^ D) * Z F := mul_le_mul_of_nonneg_right hε hZF
      _ ≤ (1 - r) * Z U := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hr₁)
        exact (mul_le_mul_of_nonneg_right hpow hZF).trans hF
    have hBad : cutoffIntegral μ g (1 - g i) U ≤ (1 - r) * Z U :=
      (cutoffIntegral_antitone μ hg (fun x ↦ sub_nonneg.mpr (hg i x).2) hFU).trans
        ((hfar i F (fun h ↦ hi (hFU h)) hDisj).trans hSmall)
    have hJoin := cutoffIntegral_insert_add μ g hi
    change Z (insert i U) + cutoffIntegral μ g (1 - g i) U = Z U at hJoin
    linarith

omit [DecidableEq ι] in
/-- A marked mass bound transfers across cutoff restoration before any
division by a partition. This also applies at zero-mass exterior data. -/
theorem marked_le_scaled_partition {g : ι → C(X, ℝ)}
    (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1)
    {M : C(X, ℝ)} (hM : ∀ x, 0 ≤ M x)
    {F T : Finset ι} (hFT : F ⊆ T) {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hT : r ^ (T.card - F.card) * cutoffIntegral μ g 1 F ≤ cutoffIntegral μ g 1 T)
    (hmark : cutoffIntegral μ g M F ≤ K * cutoffIntegral μ g 1 F) :
    cutoffIntegral μ g M T ≤ (K / r ^ (T.card - F.card)) * cutoffIntegral μ g 1 T := by
  have hp : 0 < r ^ (T.card - F.card) := pow_pos hr _
  calc
    _ ≤ K * cutoffIntegral μ g 1 F :=
      (cutoffIntegral_antitone μ hg hM hFT).trans hmark
    _ = (K / r ^ (T.card - F.card)) *
        (r ^ (T.card - F.card) * cutoffIntegral μ g 1 F) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hT (div_nonneg hK hp.le)

omit [DecidableEq ι] in
/-- A bound for a nonnegative mark with exterior cutoffs survives imposing
the remaining cutoffs. The denominator is the actual fully cut partition. -/
theorem marked_ratio_le {g : ι → C(X, ℝ)}
    (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1)
    {M : C(X, ℝ)} (hM : ∀ x, 0 ≤ M x)
    {F T : Finset ι} (hFT : F ⊆ T) {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hF : 0 < cutoffIntegral μ g 1 F)
    (hT : r ^ (T.card - F.card) * cutoffIntegral μ g 1 F ≤ cutoffIntegral μ g 1 T)
    (hmark : cutoffIntegral μ g M F ≤ K * cutoffIntegral μ g 1 F) :
    cutoffIntegral μ g M T / cutoffIntegral μ g 1 T ≤ K / r ^ (T.card - F.card) := by
  have hp : 0 < r ^ (T.card - F.card) := pow_pos hr _
  have hz := (mul_pos hp hF).trans_le hT
  exact (div_le_iff₀ hz).mpr (marked_le_scaled_partition μ hg hM hFT hr hK hT hmark)

/-- Summing the same binary cutoff labels on two fields retains one local
agreement factor per cutoff site. -/
theorem sum_shared_cutoff_products_eq (s : Finset ι) (g h : ι → ℝ) :
    (∑ t ∈ s.powerset,
      ((∏ i ∈ t, g i) * ∏ i ∈ s \ t, (1 - g i)) *
        ((∏ i ∈ t, h i) * ∏ i ∈ s \ t, (1 - h i))) =
      ∏ i ∈ s, (g i * h i + (1 - g i) * (1 - h i)) := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Finset.prod_mul_distrib]
  ring

/-- Independent positive masses with a shared label restriction can be
bounded using the product of the unlabelled sums and the common partition.
The sector contributions on the left remain defined at zero sector mass. -/
theorem sum_shared_marked_mass_le {κ : Type*} (s : Finset κ)
    {a b : κ → ℝ} {Z N p : ℝ} (hZ : 0 < Z)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hN : (∑ i ∈ s, a i) ≤ N) (hp : (∑ i ∈ s, b i) ≤ Z * p) :
    (∑ i ∈ s, a i * b i) / Z ^ 2 ≤ (N / Z) * p := by
  have hNp : 0 ≤ N := (Finset.sum_nonneg ha).trans hN
  have hprod : (∑ i ∈ s, a i * b i) ≤ N * (Z * p) := calc
    _ ≤ ∑ i ∈ s, a i * (∑ j ∈ s, b j) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (Finset.single_le_sum hb hi) (ha i hi)
    _ = (∑ i ∈ s, a i) * (∑ j ∈ s, b j) := (Finset.sum_mul _ _ _).symm
    _ ≤ N * (∑ j ∈ s, b j) := mul_le_mul_of_nonneg_right hN (Finset.sum_nonneg hb)
    _ ≤ N * (Z * p) := mul_le_mul_of_nonneg_left hp hNp
  refine (div_le_div_of_nonneg_right hprod (sq_nonneg Z)).trans_eq ?_
  field_simp

omit [DecidableEq ι] in
/-- An inward deformation that raises every factor and restores the
selected factors above a positive floor pays the original square roots. -/
theorem prod_softened_le_of_inward {κ : Type*} [DecidableEq κ]
    {S T : Finset κ} (hST : S ⊆ T) {g h : κ → ℝ} {q : ℝ} (hq : 0 < q)
    (hg : ∀ i ∈ T, 0 ≤ g i) (hgh : ∀ i ∈ T, g i ≤ h i)
    (hfloor : ∀ i ∈ S, q ^ 2 ≤ h i) :
    (∏ i ∈ T \ S, g i) * (∏ i ∈ S, Real.sqrt (g i)) ≤
      q⁻¹ ^ S.card * (∏ i ∈ T, h i) := by
  have hsoft (i : κ) (hi : i ∈ S) : Real.sqrt (g i) ≤ q⁻¹ * h i := by
    have hh := (hg i (hST hi)).trans (hgh i (hST hi))
    have hs : q ≤ Real.sqrt (h i) := by
      rw [← Real.sqrt_sq hq.le]
      exact Real.sqrt_le_sqrt (hfloor i hi)
    refine (Real.sqrt_le_sqrt (hgh i (hST hi))).trans ?_
    rw [inv_mul_eq_div, le_div_iff₀ hq]
    calc
      Real.sqrt (h i) * q ≤ Real.sqrt (h i) * Real.sqrt (h i) :=
        mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
      _ = h i := Real.mul_self_sqrt hh
  calc
    _ ≤ (∏ i ∈ T \ S, h i) * (∏ i ∈ S, q⁻¹ * h i) :=
      mul_le_mul
        (Finset.prod_le_prod₀ (fun i hi ↦ hg i (Finset.mem_sdiff.mp hi).1)
          (fun i hi ↦ hgh i (Finset.mem_sdiff.mp hi).1))
        (Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) hsoft)
        (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
        (Finset.prod_nonneg fun i hi ↦
          (hg i (Finset.mem_sdiff.mp hi).1).trans (hgh i (Finset.mem_sdiff.mp hi).1))
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm, Finset.prod_sdiff hST]

/-- Restoring the deleted factors also pays the partition with only those
factors softened. The measure is the same in both integrals. -/
theorem softened_le_of_cutoffIntegral_ge
    (g : ι → C(X, ℝ)) (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1)
    (S T : Finset ι) {r : ℝ} (hr : 0 ≤ r)
    (hrestore : r ^ S.card * cutoffIntegral μ g 1 (T \ S) ≤ cutoffIntegral μ g 1 T) :
    r ^ S.card * (∫ x, (∏ i ∈ T \ S, g i x) * (∏ i ∈ S, Real.sqrt (g i x)) ∂μ) ≤
      cutoffIntegral μ g 1 T := by
  have hI : Integrable (fun x ↦
      (∏ i ∈ T \ S, g i x) * (∏ i ∈ S, Real.sqrt (g i x))) μ :=
    ((continuous_finsetProd _ fun i _ ↦ (g i).continuous).mul
      (continuous_finsetProd _ fun i _ ↦ (g i).continuous.sqrt)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hJ := integrable_cutoff μ g 1 (T \ S)
  apply (mul_le_mul_of_nonneg_left (integral_mono hI hJ ?_) (pow_nonneg hr _)).trans hrestore
  intro x
  have hs : (∏ i ∈ S, Real.sqrt (g i x)) ≤ 1 := Finset.prod_le_one₀
    (fun _ _ ↦ Real.sqrt_nonneg _) (fun i _ ↦ by simpa using Real.sqrt_le_sqrt (hg i x).2)
  simpa only [ContinuousMap.one_apply, one_mul] using
    mul_le_of_le_one_right (Finset.prod_nonneg fun i _ ↦ (hg i x).1) hs

end Mettapedia.ProbabilityTheory.CutoffAvoidance
