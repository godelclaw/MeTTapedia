import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingCoin

/-!
# Capacity of the zero event for matching the upper tail of the count
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct
open scoped Classical BigOperators

noncomputable section

variable {I X : Type*} [Fintype I] [Fintype X] [Nonempty X]
variable {P : X → Prop} {S T : Finset I} {i : I} {p q : ℝ}

theorem single_count (P : X → Prop) (S : Finset I) :
    (1-prob P) * prob (fun x => count P S x = 1) =
      S.card * prob P * (1-prob P)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [count,prob]
  | @insert i S hi ih =>
    have he (x : I → X) (u : X) :
        hit (count P (insert i S) (Function.update x i u) = 1) =
          hit (P u) * hit (count P S x = 0) + hit (¬ P u) * hit (count P S x = 1) := by
      rw [count_step hi]
      by_cases h : P u <;> simp [h]
    have hh : prob (fun x => count P (insert i S) x = 1) =
        prob P * prob (fun x => count P S x = 0) +
        prob (fun u => ¬ P u) * prob (fun x => count P S x = 1) := by
      unfold prob
      rw [← ReadProduct.refresh (fun x => hit (count P (insert i S) x = 1)) i]
      simp_rw [he,expect_add_distrib,← expect_mul,← mul_expect]
    rw [hh,complement,zero_count,ih,card_insert_of_notMem hi,pow_succ,Nat.cast_succ]
    ring

theorem at_most_one (P : X → Prop) (S : Finset I) :
    prob (fun x => 1 < count P S x) =
      1 - prob (fun x => count P S x = 0) - prob (fun x => count P S x = 1) := by
  have he (x : I → X) : hit (1 < count P S x) =
      1 - hit (count P S x = 0) - hit (count P S x = 1) := by
    rcases (show count P S x = 0 ∨ count P S x = 1 ∨ 1 < count P S x by omega) with h|h|h
    · simp [h]
    · simp [h]
    rw [hit_true h,hit_false (by omega : count P S x ≠ 0),
      hit_false (by omega : count P S x ≠ 1)]
    ring
  simp_rw [prob,he,expect_sub_distrib,Fintype.expect_const]

theorem enough (h : 0 < 1-prob P)
    (he : 1-prob P ≤ (2*(1-prob P) + S.card*prob P) * (1-prob P)^S.card) :
    prob (fun x => 1 < count P S x) ≤ prob (fun x => count P S x = 0) := by
  rw [at_most_one,zero_count]
  apply le_of_mul_le_mul_left _ h
  linarith only [he,single_count P S]

theorem match_count (h : 0 < 1-prob P)
    (he : 1-prob P ≤ (2*(1-prob P) + S.card*prob P) * (1-prob P)^S.card) :
    ∃ σ : Equiv.Perm (I → X),
      selected (fun x => count P S x = 0) (fun x => count P S x) σ =
        min (S.card*prob P) (S.card*prob P-1+2*(1-prob P)^S.card) := by
  simpa only [mean_count,zero_count] using first_two (count P S) (enough h he)

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
