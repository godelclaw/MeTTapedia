import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Forcing a whole pattern with paired changes of variables

Two measure-preserving changes can both take the complement of an event
into the event even when neither has a good density comparison by itself.
A bound on the product of the two density ratios suffices. Other events
can be kept fixed, so the estimate iterates without independence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Real Finset

namespace Mettapedia.ProbabilityTheory.PairedShift

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {W : X → ℝ}

private theorem two_logs {a b c K : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 2*log a - log b - log c ≤ 2*K) :
    2 * a ≤ exp K * (b + c) := by
  have he : a*a ≤ exp K * exp K * (b*c) := by
    refine (log_le_log_iff (by positivity) (by positivity)).mp ?_
    rw [log_mul ha.ne' ha.ne',log_mul (by positivity) (by positivity),
      log_mul (exp_pos K).ne' (exp_pos K).ne',log_exp,log_mul hb.ne' hc.ne']
    linarith
  have hi := mul_nonneg (sq_nonneg (exp K)) (sq_nonneg (b-c))
  by_contra! h'
  nlinarith [pow_lt_pow_left₀ h' (by positivity) (show (2:ℕ) ≠ 0 by decide)]

/-- A lower bound on the weight of an event inside any region
preserved by both shifts. The shifts need not preserve the density. -/
theorem hit (hw : ∀ x, 0 < W x) (hi : Integrable W μ)
    {A E : Set X} (ha : MeasurableSet A) (he : MeasurableSet E)
    {f g : X → X} (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (hmove : ∀ x ∈ A, x ∉ E → f x ∈ A ∩ E ∧ g x ∈ A ∩ E)
    {K : ℝ} (h : ∀ x, 2 * log (W x) - log (W (f x)) - log (W (g x)) ≤ 2 * K) :
    (1+exp K)⁻¹ * (∫ x in A, W x ∂μ) ≤ ∫ x in A ∩ E, W x ∂μ := by
  let V := (A ∩ E).indicator W
  have hm := ha.inter he
  have hv : Integrable V μ := hi.indicator hm
  have hp (x : X) : 0 ≤ V x := Set.indicator_nonneg (fun _ _ => (hw _).le) _
  have ht (x : X) : 2 * (A \ (A ∩ E)).indicator W x ≤ exp K * (V (f x) + V (g x)) := by
    by_cases hx : x ∈ A \ (A ∩ E)
    · obtain ⟨hl,hr⟩ := hmove x hx.1 fun h' => hx.2 ⟨hx.1,h'⟩
      unfold V
      rw [Set.indicator_of_mem hx,Set.indicator_of_mem hl,Set.indicator_of_mem hr]
      exact two_logs (hw x) (hw _) (hw _) (h x)
    · rw [Set.indicator_of_notMem hx,mul_zero]
      exact mul_nonneg (exp_pos _).le (add_nonneg (hp _) (hp _))
  have hs {u : X → X} (hu : MeasurePreserving u μ μ) :
      Integrable (fun x => V (u x)) μ ∧ (∫ x, V (u x) ∂μ) = ∫ x in A ∩ E, W x ∂μ := by
    refine ⟨(hu.integrable_comp hv.aestronglyMeasurable).mpr hv,?_⟩
    rw [← integral_map hu.measurable.aemeasurable (show AEStronglyMeasurable V (μ.map u) by
      rw [hu.map_eq]; exact hv.aestronglyMeasurable),hu.map_eq]
    exact integral_indicator hm
  have hy := integral_mono ((hi.indicator (ha.diff hm)).const_mul 2)
    (((hs hf).1.add (hs hg).1).const_mul (exp K)) ht
  simp only [Pi.add_apply,integral_const_mul,integral_indicator (ha.diff hm),
    setIntegral_sdiff hm hi.integrableOn Set.inter_subset_left,integral_add (hs hf).1 (hs hg).1,
    (hs hf).2,(hs hg).2] at hy
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith


variable {ι κ : Type*}

theorem all_hit (hw : ∀ x, 0 < W x) (hi : Integrable W μ)
    {A : Set X} (ha : MeasurableSet A)
    {E : κ → Set X} (he : ∀ j, MeasurableSet (E j))
    {f g : κ → X → X} (hf : ∀ j, MeasurePreserving (f j) μ μ)
    (hg : ∀ j, MeasurePreserving (g j) μ μ)
    (hmove : ∀ j x, x ∉ E j → f j x ∈ E j ∧ g j x ∈ E j)
    (hkeep : ∀ j k, j ≠ k → ∀ x ∈ E k, f j x ∈ E k ∧ g j x ∈ E k)
    (hA : ∀ j x, x ∈ A → f j x ∈ A ∧ g j x ∈ A)
    {K : ℝ} (h : ∀ j x, 2 * log (W x) - log (W (f j x)) - log (W (g j x)) ≤ 2 * K)
    (T : Finset κ) :
    ((1+exp K)⁻¹)^T.card * (∫ x in A, W x ∂μ) ≤ ∫ x in A ∩ (⋂ j ∈ T, E j), W x ∂μ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    let B := A ∩ (⋂ k ∈ T, E k)
    have hb : MeasurableSet B := ha.inter (T.measurableSet_biInter fun k _ => he k)
    have hd : A ∩ (⋂ k ∈ insert j T, E k) = B ∩ E j := by
      ext x
      simp only [B,Set.mem_inter_iff,Set.mem_iInter,mem_insert]
      constructor
      · rintro ⟨hx,ht⟩
        exact ⟨⟨hx,fun k hk => ht k (Or.inr hk)⟩,ht j (Or.inl rfl)⟩
      · rintro ⟨⟨hx,ht⟩,hjx⟩
        refine ⟨hx,fun k hk => ?_⟩
        rcases hk with rfl|hk
        · exact hjx
        · exact ht k hk
    rw [hd,card_insert_of_notMem hj,pow_succ',mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ih (by positivity))
      (hit hw hi hb (he j) (hf j) (hg j) ?_ (h j))
    intro x hx hn
    obtain ⟨hl,hr⟩ := hmove j x hn
    obtain ⟨hal,har⟩ := hA j x hx.1
    have hh (k : κ) (hk : k ∈ T) := hkeep j k (by rintro rfl; contradiction) x
      (Set.mem_iInter₂.mp hx.2 k hk)
    exact ⟨⟨⟨hal,Set.mem_iInter₂.mpr fun k hk => (hh k hk).1⟩,hl⟩,
      ⟨⟨har,Set.mem_iInter₂.mpr fun k hk => (hh k hk).2⟩,hr⟩⟩


/-- The probability that each of a list of patterns misses at least
one requirement is bounded by the independent Bernoulli expression.
The underlying random variables can be dependent. -/
theorem avoid (hw : ∀ x, 0 < W x) (hi : Integrable W μ)
    {E : ι → κ → Set X} (he : ∀ i j, MeasurableSet (E i j))
    {f g : ι → κ → X → X} (hf : ∀ i j, MeasurePreserving (f i j) μ μ)
    (hg : ∀ i j, MeasurePreserving (g i j) μ μ)
    (hmove : ∀ i j x, x ∉ E i j → f i j x ∈ E i j ∧ g i j x ∈ E i j)
    (hkeep : ∀ i j a b, (i,j) ≠ (a,b) → ∀ x,
      (f i j x ∈ E a b ↔ x ∈ E a b) ∧ (g i j x ∈ E a b ↔ x ∈ E a b))
    {K : ℝ} (h : ∀ i j x,
      2 * log (W x) - log (W (f i j x)) - log (W (g i j x)) ≤ 2 * K)
    (S : Finset ι) (T : Finset κ) :
    (∫ x in ⋂ i ∈ S, (⋂ j ∈ T, E i j)ᶜ, W x ∂μ) ≤
      (1-((1+exp K)⁻¹)^T.card)^S.card * ∫ x, W x ∂μ := by
  classical
  have hp : (1+exp K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [exp_pos K])
  have hn := sub_nonneg.mpr (pow_le_one₀ (by positivity) hp (n := T.card))
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi' ih =>
    let F (a : ι) := ⋂ j ∈ T, E a j
    have hm (a : ι) : MeasurableSet (F a) := T.measurableSet_biInter fun j _ => he a j
    let A := ⋂ a ∈ S, (F a)ᶜ
    have ha : MeasurableSet A := S.measurableSet_biInter fun a _ => (hm a).compl
    have hA (j : κ) (x : X) (hx : x ∈ A) : f i j x ∈ A ∧ g i j x ∈ A := by
      have hh (a : ι) (ha' : a ∈ S) (b : κ) :=
        hkeep i j a b (by simp [show i ≠ a by rintro rfl; contradiction]) x
      constructor
      · exact Set.mem_iInter₂.mpr fun a ha' h' => Set.mem_iInter₂.mp hx a ha'
          (Set.mem_iInter₂.mpr fun b hb => (hh a ha' b).1.mp (Set.mem_iInter₂.mp h' b hb))
      · exact Set.mem_iInter₂.mpr fun a ha' h' => Set.mem_iInter₂.mp hx a ha'
          (Set.mem_iInter₂.mpr fun b hb => (hh a ha' b).2.mp (Set.mem_iInter₂.mp h' b hb))
    have ht := all_hit hw hi ha (he i) (hf i) (hg i) (hmove i)
      (fun j k hjk x hx => by
        obtain ⟨hl,hr⟩ := hkeep i j i k (by simp [hjk]) x
        exact ⟨hl.mpr hx,hr.mpr hx⟩) hA (h i) T
    have hd : (⋂ a ∈ insert i S, (F a)ᶜ) = A \ (A ∩ F i) := by
      ext x
      simp only [A,Set.mem_inter_iff,Set.mem_iInter,Set.mem_sdiff,Set.mem_compl_iff,mem_insert]
      grind
    change (∫ x in ⋂ a ∈ insert i S, (F a)ᶜ, W x ∂μ) ≤ _
    rw [hd,setIntegral_sdiff (ha.inter (hm i)) hi.integrableOn Set.inter_subset_left,
      card_insert_of_notMem hi',pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hn)
    change _ ≤ (1-_) * ∫ x in A, W x ∂μ
    unfold F
    linarith
end Mettapedia.ProbabilityTheory.PairedShift
