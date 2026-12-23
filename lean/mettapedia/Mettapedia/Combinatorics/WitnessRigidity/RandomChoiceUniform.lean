import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform independent finite tables
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
open Finset
open scoped Classical
variable {X I : Type*} [Fintype X] [Nonempty X] [Fintype I] [DecidableEq I]


def prob (P : X → Prop) : ℚ :=
  (∑ x : X, if P x then (1:ℚ) else 0) / Fintype.card X

theorem total : prob (fun _ : X => True) = 1 := by
  have hn : (Fintype.card X : ℚ) ≠ 0 := by positivity
  simp [prob,hn]

theorem compl (P : X → Prop) : prob (fun x => ¬ P x) = 1 - prob P := by
  rw [← total (X := X)]
  unfold prob
  rw [← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

omit [Nonempty X] in
theorem mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : prob P ≤ prob Q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  by_cases hh : P x
  · simp [hh,h _ hh]
  simp [hh]
  split <;> norm_num

omit [Nonempty X] in
theorem combine (P Q : X → Prop) : prob (fun x => P x ∨ Q x) ≤ prob P + prob Q := by
  unfold prob
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> norm_num [hp,hq]

omit [Nonempty X] [DecidableEq I] in
theorem union (P : I → X → Prop) :
    prob (fun x => ∃ i, P i x) ≤ ∑ i, prob (P i) := by
  unfold prob
  simp only [div_eq_mul_inv]
  rw [← sum_mul,sum_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  have hn (i : I) (_ : i ∈ (univ : Finset I)) : (0:ℚ) ≤ if P i x then 1 else 0 := by
    split <;> norm_num
  by_cases h : ∃ i, P i x
  · rw [ite_eq_left h]
    obtain ⟨i,hi⟩ := h
    simpa [hi] using single_le_sum hn (mem_univ i)
  rw [ite_eq_right h]
  exact sum_nonneg hn

omit [Nonempty X] in
theorem independent (P : I → X → Prop) :
    prob (fun z : I → X => ∀ i, P i (z i)) = ∏ i, prob (P i) := by
  unfold prob
  rw [prod_div_distrib,Fintype.prod_sum,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]
  congr 1
  apply sum_congr rfl
  intro x _
  simp [prod_boole]

omit [Nonempty X] in
theorem power (P : X → Prop) (I : Type*) [Fintype I] [DecidableEq I] :
    prob (fun z : I → X => ∀ i, P (z i)) = prob P ^ Fintype.card I := by
  simpa using independent (fun _ : I => P)

theorem one (P : X → Prop) (j : I) :
    prob (fun z : I → X => P (z j)) = prob P := by
  let Q (i : I) (x : X) := i = j → P x
  have h (z : I → X) : (∀ i, Q i (z i)) ↔ P (z j) := by simp [Q]
  have hh (i : I) : prob (Q i) = if i = j then prob P else 1 := by
    by_cases he : i = j
    · simp [Q,he]
    simpa [Q,he] using (total (X := X))
  simpa only [h,hh,Fintype.prod_ite_eq'] using independent Q

end Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
