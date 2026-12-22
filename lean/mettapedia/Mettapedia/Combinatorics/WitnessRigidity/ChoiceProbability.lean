import Mettapedia.Combinatorics.WitnessRigidity.ChoiceForest
import Mettapedia.Algebra.QuantaleWeakness
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card
import Mathlib.Data.ENNReal.BigOperators

/-!
# Adaptive pair weights

We measure equivalence events by probability-weighted weakness.
Allowing the distribution to depend on the observer makes the test exact.
A useful certificate can restrict to a smaller family of distributions.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Choice
open Mettapedia.Algebra.QuantaleWeakness Finset
open scoped ENNReal
open Classical

variable {X Y Z : Type*} [Fintype X]

def pairs (f : X → Y) : Finset (X × X) := {p | f p.1 = f p.2}

theorem mem_pairs {f : X → Y} {p : X × X} : p ∈ pairs f ↔ f p.1 = f p.2 := by
  simp [pairs]

theorem mass_mono (p : ProbWeight X) {f : X → Y} {g : X → Z}
    (h : ∀ x y, f x = f y → g x = g y) :
    probWeakness p (pairs f) ≤ probWeakness p (pairs g) :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ m => mem_pairs.mpr (h _ _ (mem_pairs.mp m))) (fun _ _ _ => zero_le)

def fibre (p : ProbWeight X) (f : X → Y) (y : Set.range f) : ℝ≥0∞ :=
  ∑ x, if Set.rangeFactorization f x = y then p.μ x else 0

theorem total (p : ProbWeight X) (f : X → Y) :
    (∑ y, fibre p f y) = 1 := by
  unfold fibre
  rw [sum_comm]
  simpa using p.sum_one

theorem squares (p : ProbWeight X) (f : X → Y) :
    probWeakness p (pairs f) = ∑ y, fibre p f y ^ 2 := by
  unfold probWeakness pairs fibre
  rw [sum_filter,Fintype.sum_prod_type]
  simp only [sq,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := (univ : Finset (Set.range f)))]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]
  simp [mul_sum,mul_ite,eq_comm,Subtype.ext_iff]

theorem cauchy {I : Type*} [Fintype I] (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1) :
    1 ≤ (Fintype.card I : ℝ≥0∞) * ∑ i, w i ^ 2 := by
  have fin := ENNReal.sum_ne_top.mp (hw ▸ ENNReal.one_ne_top : ∑ i, w i ≠ ∞)
  have f2 (i : I) (hi : i ∈ univ) : w i ^ 2 ≠ ∞ := ENNReal.pow_ne_top (fin i hi)
  rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.sum_ne_top.mpr f2)),
    ENNReal.toReal_mul,ENNReal.toReal_sum f2]
  have s := ENNReal.toReal_sum fin
  rw [hw,ENNReal.toReal_one] at s
  simpa [← s,ENNReal.toReal_pow] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℝ)) (fun i => (w i).toReal)

theorem bound (p : ProbWeight X) (f : X → Y) :
    1 ≤ ((Set.range f).ncard : ℝ≥0∞) * probWeakness p (pairs f) := by
  rw [squares,← Set.fintypeCard_eq_ncard]
  exact cauchy _ (total p f)

theorem attain [Nonempty X] (f : X → Y) :
    ∃ p : ProbWeight X, ((Set.range f).ncard : ℝ≥0∞) * probWeakness p (pairs f) = 1 := by
  let g := Set.rangeFactorization f
  obtain ⟨s,hs⟩ := Function.surjective_iff_hasRightInverse.mp
    (show Function.Surjective g from Set.rangeFactorization_surjective)
  let c : ℝ≥0∞ := (Fintype.card (Set.range f) : ℝ≥0∞)⁻¹
  have hc : (Fintype.card (Set.range f) : ℝ≥0∞) * c = 1 :=
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_pos.ne') (ENNReal.natCast_ne_top _)
  let μ (x : X) := if s (g x) = x then c else 0
  have fibre_sum (y : Set.range f) : (∑ x, if g x = y then μ x else 0) = c := by
    rw [sum_eq_single (s y)]
    · simp [μ,hs y]
    · intro x _ h
      by_cases e : g x = y
      · simp [μ,e,Ne.symm h]
      · simp [e]
    · simp
  have hμ : ∑ x, μ x = 1 := by
    have e := sum_congr (s₁ := univ) rfl fun y _ => fibre_sum y
    rw [sum_comm] at e
    simpa only [sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,nsmul_eq_mul,hc] using e
  let p : ProbWeight X := ⟨⟨μ⟩,hμ⟩
  refine ⟨p,?_⟩
  rw [squares,← Set.fintypeCard_eq_ncard]
  have e : ∀ y, fibre p f y = c := fibre_sum
  simp only [e,sum_const,card_univ,nsmul_eq_mul,sq,← mul_assoc,hc]
  rw [mul_one,hc]

theorem test {c : ℝ≥0∞} {a b : ℕ} (h : 1 ≤ (a : ℝ≥0∞) * c)
    (e : (b : ℝ≥0∞) * c ≤ 1) : b ≤ a := by
  by_contra! lt
  have p : c ≠ 0 := by intro z; simp [z] at h
  have f : c ≠ ∞ := by
    intro z
    have ne : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt lt).ne'
    rw [z,ENNReal.mul_top ne] at e
    exact ENNReal.one_ne_top (top_unique e)
  exact (ENNReal.mul_lt_mul_left p f (by exact_mod_cast lt : (a : ℝ≥0∞) < b)).not_ge
    (e.trans h)

theorem weight_iff [Nonempty X] (f : X → Y) (n : ℕ) :
    n ≤ (Set.range f).ncard ↔
      ∃ p : ProbWeight X, (n : ℝ≥0∞) * probWeakness p (pairs f) ≤ 1 := by
  constructor
  · intro hn
    obtain ⟨p,hp⟩ := attain f
    exact ⟨p,(mul_le_mul_left (by exact_mod_cast hn :
      (n : ℝ≥0∞) ≤ (Set.range f).ncard) _).trans_eq hp⟩
  · rintro ⟨p,h⟩
    exact test (bound p f) h

/-- Only maximal completions need certificates. A different distribution
may be used at each one. -/
theorem adaptive [Nonempty X] (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    (D : Set V) (φ : X → V) (n : ℕ) :
    (∀ T : Forest X, Safe D (T.requests F φ) → T.edges + n ≤ Nat.card X) ↔
    ∀ K : Submodule F V, Maximal (Safe D) K →
      ∃ p : ProbWeight X, (n : ℝ≥0∞) * probWeakness p (pairs (view K φ)) ≤ 1 := by
  rw [← forest_iff,maximal_iff]
  simp only [weight_iff]

end Mettapedia.Combinatorics.WitnessRigidity.Choice
