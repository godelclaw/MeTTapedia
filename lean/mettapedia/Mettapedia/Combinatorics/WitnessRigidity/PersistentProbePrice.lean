import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mettapedia.Combinatorics.WitnessRigidity.Queries

/-!
# The cost of deleting a site in the Bollobás set pairs inequality
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}


def weight (a b : ℕ) : ℝ := 1 / ((a+b).choose a : ℝ)

theorem weight_pos (a b : ℕ) : 0 < weight a b := by
  exact one_div_pos.mpr (by exact_mod_cast Nat.choose_pos (Nat.le_add_right a b))

theorem weight_eq (a b : ℕ) : weight a b * (a+b).choose a = 1 :=
  div_mul_cancel₀ _ (by exact_mod_cast (Nat.choose_pos (Nat.le_add_right a b)).ne')

theorem predecessor (ha : 0 < a) (b : ℕ) :
    (a:ℝ) * weight (a-1) b = ((a:ℝ)+b) * weight a b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.succ_sub_one,weight,weight,mul_one_div,mul_one_div]
  have h₁ := Nat.choose_pos (Nat.le_add_right k b)
  have h₂ := Nat.choose_pos (Nat.le_add_right (k+1) b)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have he := Nat.add_one_mul_choose_eq (k+b) k
  rw [show k+b+1 = k.succ+b by omega,mul_comm _ (k+1)] at he
  exact_mod_cast he.symm

def reduced (A B : Finset I) (i : I) := if i ∈ B then (0:ℝ) else weight (A.erase i).card B.card

theorem total_reduced (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B) (hne : A.Nonempty) :
    (∑ i ∈ S, reduced A B i) = S.card * weight A.card B.card := by
  have hc : A ∪ B ⊆ S := union_subset ha hb
  have hh (i : I) (hs : i ∈ S) : reduced A B i =
      (if i ∈ A then weight (A.card-1) B.card else 0) +
      (if i ∈ S \ (A ∪ B) then weight A.card B.card else 0) := by
    by_cases hi : i ∈ A
    · simp [reduced,hi,disjoint_left.mp hd hi,card_erase_of_mem hi]
    by_cases hj : i ∈ B <;> simp [reduced,hi,hj,hs]
  rw [sum_congr rfl hh,sum_add_distrib,
    ← sum_filter,← sum_filter,show S.filter (· ∈ A) = A by ext; simp; grind,
    show S.filter (· ∈ S \ (A ∪ B)) = S \ (A ∪ B) by ext; simp,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_sdiff_of_subset hc,
    Nat.cast_sub (card_le_card hc),card_union_of_disjoint hd,Nat.cast_add]
  rw [predecessor (card_pos.mpr hne)]
  ring

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
