import Mettapedia.Combinatorics.WitnessRigidity.ChoiceProduct
import Mettapedia.Combinatorics.WitnessRigidity.ChoiceProbability
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Amplification with polynomial losses

The repeated map is coordinatewise. We may choose a new weight on the
*entire* repeated population for every repetition count, with arbitrary
dependence across its coordinates.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Choice
open Mettapedia.Algebra.QuantaleWeakness Finset Filter
open scoped ENNReal
open Classical

section
variable {I : Type*} [Fintype I] [DecidableEq I] {X Y : I → Type*} [∀ i, Fintype (X i)]

def product (p : ∀ i, ProbWeight (X i)) : ProbWeight (∀ i, X i) where
  μ x := ∏ i, (p i).μ (x i)
  sum_one := by rw [← Fintype.prod_sum (fun i => (p i).μ)]; simp [ProbWeight.sum_one]

theorem prob_product (p : ∀ i, ProbWeight (X i)) (f : ∀ i, X i → Y i) :
    probWeakness (product p) (pairs (Pi.map f)) =
      ∏ i, probWeakness (p i) (pairs (f i)) := by
  simp only [probWeakness,pairs,sum_filter]
  rw [Fintype.prod_sum]
  refine Eq.symm (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow I X X) _ _ fun x => ?_)
  rw [Fintype.prod_ite_zero,prod_mul_distrib]
  simp only [funext_iff,product,Equiv.arrowProdEquivProdArrow,Pi.map]
  rfl
end

/-- An unbounded subsequence of estimates suffices, including an
arbitrary fixed polynomial factor. -/
theorem amplify {a n C d : ℕ}
    (h : ∃ᶠ k : ℕ in atTop, n ^ k ≤ C * k ^ d * a ^ k) : n ≤ a := by
  by_contra! e
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt e
  have lt : (a : ℝ) / n < 1 := (div_lt_one pos).mpr (by exact_mod_cast e)
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one d (by positivity) lt).const_mul (C : ℝ)
  rw [mul_zero] at lim
  obtain ⟨k,large,small⟩ := (h.and_eventually (lim.eventually (gt_mem_nhds zero_lt_one))).exists
  change (C : ℝ) * ((k : ℝ) ^ d * ((a : ℝ) / n) ^ k) < 1 at small
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_lt_one (pow_pos pos _),← mul_assoc] at small
  exact small.not_ge (by exact_mod_cast large)

variable {X Y : Type*} [Fintype X]

def repeatMap (f : X → Y) (k : ℕ) : (Fin k → X) → Fin k → Y := Pi.map fun _ => f

theorem repetitions (f : X → Y) (k : ℕ) :
    (Set.range (repeatMap f k)).ncard = (Set.range f).ncard ^ k := by
  rw [repeatMap,count_pi,prod_const,card_univ,Fintype.card_fin]

theorem amplify_pairs (f : X → Y) (n C d : ℕ)
    (h : ∃ᶠ k : ℕ in atTop, ∃ p : ProbWeight (Fin k → X),
      (n : ℝ≥0∞) ^ k * probWeakness p (pairs (repeatMap f k)) ≤ (C : ℝ≥0∞) * k ^ d) :
    n ≤ (Set.range f).ncard := by
  apply amplify (C := C) (d := d)
  apply h.mono
  rintro k ⟨p,hp⟩
  have b := bound p (repeatMap f k)
  rw [repetitions] at b
  have g : (n : ℝ≥0∞) ^ k ≤ ((C : ℝ≥0∞) * k ^ d) * ((Set.range f).ncard : ℝ≥0∞) ^ k := by
    rw [Nat.cast_pow,mul_comm] at b
    simpa only [mul_one,← mul_assoc] using
      (mul_le_mul_right b ((n : ℝ≥0∞) ^ k)).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_left hp _)
  exact_mod_cast g

end Mettapedia.Combinatorics.WitnessRigidity.Choice
