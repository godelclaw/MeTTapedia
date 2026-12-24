import Mettapedia.ProbabilityTheory.FiniteExponentialSources
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Fractional exponential sources with exclusions

Tests are available only on subsets free of conflicts. A weight vector
with small closed neighborhoods in an elimination order is admissible
with no increase in the log price per unit of weight. To prove this we
select one subset using scores evaluated under the proposed tilt.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace Mettapedia.ProbabilityTheory.FiniteExponentialSources

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {R : ι → ι → Prop}

/-- In each nonempty subfamily there is a test whose own weight
and the weights of the remaining conflicts total at most one. -/
def Removable (s : Finset ι) (R : ι → ι → Prop) (w : ι → ℝ) : Prop :=
  ∀ t ⊆ s, t.Nonempty → ∃ i ∈ t, w i + ∑ j ∈ (t.erase i).filter (R i), w j ≤ 1

/-- Linear optimization over compatible subsets dominates evaluation
at these fractional weights. Scores can have either sign. -/
theorem select (hs : Removable s R w) (hsymm : ∀ i j, R i j → R j i)
    (hw : ∀ i ∈ s, 0 ≤ w i) (g : ι → ℝ) :
    ∃ t ⊆ s, (t : Set ι).Pairwise (fun i j => ¬ R i j) ∧
      ∑ i ∈ s, w i * g i ≤ ∑ i ∈ t, g i := by
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · exact ⟨∅, empty_subset _, by simp, by simp [h]⟩
    obtain ⟨i,hi,hb⟩ := hs s (Subset.refl _) h
    let r := s.erase i
    have hr : r ⊆ s := erase_subset _ _
    have ht : Removable r R w := fun u hu => hs u (hu.trans hr)
    have hdel := ih r (erase_ssubset hi) ht (fun j hj => hw j (hr hj))
    rw [← add_sum_erase _ _ hi]
    by_cases hpos : 0 ≤ g i
    · let f := fun j => g j - if R i j then g i else 0
      obtain ⟨t,ht',htp,hg⟩ := hdel f
      have hh : w i * g i + ∑ j ∈ r, w j * g j ≤ g i + ∑ j ∈ t, f j := by
        refine le_trans ?_ (add_le_add_right hg _)
        simp only [f, mul_sub, mul_ite, mul_zero, sum_sub_distrib, ← sum_filter, ← sum_mul]
        change w i + ∑ j ∈ r.filter (R i), w j ≤ 1 at hb
        linarith only [mul_le_mul_of_nonneg_right hb hpos]
      by_cases he : (t.filter (R i)).Nonempty
      · refine ⟨t, ht'.trans hr, htp, hh.trans ?_⟩
        simp only [f, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
        have hn : (1:ℝ) ≤ #(t.filter (R i)) := by exact_mod_cast he.card_pos
        linarith only [mul_le_mul_of_nonneg_right hn hpos]
      · have ht₀ (j : ι) (hj : j ∈ t) : ¬ R i j :=
          fun h => he ⟨j, mem_filter.mpr ⟨hj,h⟩⟩
        have hn : i ∉ t := fun h => notMem_erase i s (ht' h)
        refine ⟨insert i t, insert_subset hi (ht'.trans hr), ?_, hh.trans_eq ?_⟩
        · rw [coe_insert]
          exact htp.insert (fun j hj _ => ⟨ht₀ j hj, fun h => ht₀ j hj (hsymm j i h)⟩)
        · rw [sum_insert hn]
          exact congrArg (g i + ·) (sum_congr rfl fun j hj => by simp [f, ht₀ j hj])
    · obtain ⟨t,ht',htp,hg⟩ := hdel g
      exact ⟨t, ht'.trans hr, htp, (add_le_of_nonpos_left
        (mul_nonpos_of_nonneg_of_nonpos (hw i hi) (not_le.mp hpos).le)).trans hg⟩

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Selection can depend on the scores of every test. In particular
one can use different admissibility relations on different grids. -/
theorem source_of_selection (f : ι → Ω → ℝ) (hf : ∀ i, Continuous (f i))
    (eligible : Finset ι → Prop)
    (hsel : ∀ g : ι → ℝ, ∃ t, eligible t ∧ ∑ i ∈ s, w i * g i ≤ ∑ i ∈ t, g i)
    (htest : ∀ t, eligible t → (∫ x, Real.exp (∑ i ∈ t, f i x) ∂μ) ≤ 1) :
    (∫ x, Real.exp (∑ i ∈ s, w i * f i x) ∂μ) ≤ 1 := by
  let F (x : Ω) := ∑ i ∈ s, w i * f i x
  let g (i : ι) := ∫ x, Real.exp (F x) * f i x ∂μ
  obtain ⟨t,ht,hs⟩ := hsel g
  let G (x : Ω) := ∑ i ∈ t, f i x
  have hc : Continuous F := by unfold F; fun_prop
  have hd : Continuous G := by unfold G; fun_prop
  have hi {h : Ω → ℝ} (hh : Continuous h) : Integrable h μ :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : Ω) : Real.exp (F x) + (Real.exp (F x) * G x - Real.exp (F x) * F x)
      ≤ Real.exp (G x) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (G x-F x)) (Real.exp_pos (F x)).le
    rw [← Real.exp_add, add_sub_cancel] at h
    linarith
  have hm := integral_mono ((hi hc.rexp).add
    ((hi (hc.rexp.mul hd)).sub (hi (hc.rexp.mul hc)))) (hi hd.rexp) he
  rw [integral_add' (hi hc.rexp) ((hi (hc.rexp.mul hd)).sub (hi (hc.rexp.mul hc))),
    integral_sub' (hi (hc.rexp.mul hd)) (hi (hc.rexp.mul hc))] at hm
  simp only [Pi.mul_apply] at hm
  have hg : (∫ x, Real.exp (F x)*G x ∂μ) = ∑ i ∈ t, g i := by
    simp only [G, mul_sum]
    exact integral_finsetSum t fun i _ => hi (hc.rexp.mul (hf i))
  have hw : (∫ x, Real.exp (F x)*F x ∂μ) = ∑ i ∈ s, w i * g i := by
    have he (x : Ω) : Real.exp (F x)*F x = ∑ i ∈ s, w i*(Real.exp (F x)*f i x) := by
      simp only [F,mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm ..
    simp_rw [he]
    have hi' (i : ι) : Integrable (fun x => Real.exp (F x) * f i x) μ := hi (hc.rexp.mul (hf i))
    rw [integral_finsetSum s (fun i _ => (hi' i).const_mul (w i))]
    simp only [integral_const_mul, g]
  rw [hg,hw] at hm
  exact le_trans (le_add_of_nonneg_right (sub_nonneg.mpr hs)) (hm.trans (htest t ht))

theorem sparse_source (hs : Removable s R w) (hsymm : ∀ i j, R i j → R j i)
    (hw : ∀ i ∈ s, 0 ≤ w i) (f : ι → Ω → ℝ) (hf : ∀ i, Continuous (f i))
    (htest : ∀ t ⊆ s, (t : Set ι).Pairwise (fun i j => ¬ R i j) →
      (∫ x, Real.exp (∑ i ∈ t, f i x) ∂μ) ≤ 1) :
    (∫ x, Real.exp (∑ i ∈ s, w i * f i x) ∂μ) ≤ 1 := by
  refine source_of_selection μ f hf
    (fun t => t ⊆ s ∧ (t : Set ι).Pairwise (fun i j => ¬ R i j)) ?_
    (fun t h => htest t h.1 h.2)
  intro g
  obtain ⟨t,ht,hp,he⟩ := select hs hsymm hw g
  exact ⟨t, ⟨ht,hp⟩, he⟩

/-- For nested or disjoint tiles the pointwise load bound suffices.
Several occurrences may use the very same tile. -/
theorem laminar {α : Type*} (A : ι → Finset α)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∀ i ∈ s, (A i).Nonempty)
    (hn : ∀ i ∈ s, ∀ j ∈ s, ¬Disjoint (A i) (A j) → A i ⊆ A j ∨ A j ⊆ A i)
    (hc : ∀ x, ∑ i ∈ s.filter (fun i => x ∈ A i), w i ≤ 1) :
    Removable s (fun i j => ¬Disjoint (A i) (A j)) w := by
  intro t ht ht'
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image t (fun i => #(A i)) ht'
  obtain ⟨x,hx⟩ := hne i (ht hi)
  let R := fun i j => ¬Disjoint (A i) (A j)
  let : DecidablePred (R i) := fun j => Classical.propDecidable _
  let r := (t.erase i).filter (R i)
  refine ⟨i,hi,?_⟩
  have he : insert i r ⊆ s.filter (fun j => x ∈ A j) := by
    intro j hj
    rcases mem_insert.mp hj with h|h
    · subst j; exact mem_filter.mpr ⟨ht hi,hx⟩
    obtain ⟨hg,ho⟩ := mem_filter.mp h
    have hj' := ht (mem_erase.mp hg).2
    refine mem_filter.mpr ⟨hj',?_⟩
    rcases hn i (ht hi) j hj' ho with ha|ha
    · exact ha hx
    · have hji := eq_of_subset_of_card_le ha (hmin j (mem_erase.mp hg).2)
      exact hji.symm ▸ hx
  have hn' : i ∉ r := fun h => notMem_erase i t (mem_filter.mp h).1
  change w i + ∑ j ∈ r, w j ≤ 1
  rw [← sum_insert hn']
  exact (sum_le_sum_of_subset_of_nonneg he (fun j hj _ => hw j (mem_filter.mp hj).1)).trans
    (hc x)

end Mettapedia.ProbabilityTheory.FiniteExponentialSources
