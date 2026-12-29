import Mettapedia.Combinatorics.WitnessRigidity.SkipLawBulk

/-!
# Revealing members of a set independently with probability 99/100
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {J : Type*} {A F E T : Finset J} {i : J}

def ticket (A T : Finset J) : ℝ := if T ⊆ A then 99^T.card * (1/100)^A.card else 0

theorem ticket_nonneg (A T : Finset J) : 0 ≤ ticket A T := by
  unfold ticket
  split <;> positivity

theorem reveal_sum (h : F ⊆ A) :
    (∑ T ∈ A.powerset, if F ⊆ T then (99:ℝ)^T.card else 0) =
      99^F.card * 100^(A \ F).card := by
  let g (i : J) : ℝ := if i ∈ F then 0 else 1
  have he : (∏ i ∈ A, (99+g i)) = 99^F.card * 100^(A \ F).card := by
    rw [← prod_sdiff h,mul_comm]
    congr 1
    · rw [← prod_const]
      exact prod_congr rfl fun i hi => by simp [g,hi]
    · rw [← prod_const]
      exact prod_congr rfl fun i hi => by norm_num [g,(mem_sdiff.mp hi).2]
  rw [← he,prod_add (fun _ => 99) g]
  apply sum_congr rfl
  intro T _
  by_cases hh : F ⊆ T
  · have hg : (∏ i ∈ A \ T, g i) = 1 := prod_eq_one fun i hi =>
      ite_eq_right (fun hf => (mem_sdiff.mp hi).2 (hh hf))
    simp [hh,hg]
  · obtain ⟨i,hi,hu⟩ := not_subset.mp hh
    have hg : (∏ i ∈ A \ T, g i) = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨h hi,hu⟩) (by simp [g,hi])
    simp [hh,hg]

variable [Fintype J]

theorem ticket_total (h : F ⊆ A) :
    (∑ T : Finset J, if F ⊆ T then ticket A T else 0) = (99/100:ℝ)^F.card := by
  have he : A.powerset = univ.filter (fun T => T ⊆ A) := by ext; simp
  have hg := reveal_sum h
  rw [he,sum_filter] at hg
  calc
    _ = (∑ T : Finset J, if T ⊆ A then if F ⊆ T then (99:ℝ)^T.card else 0 else 0)
          * (1/100)^A.card := by
      rw [sum_mul]
      exact sum_congr rfl fun T _ => by by_cases ht : T ⊆ A <;>
        by_cases hf : F ⊆ T <;> simp [ticket,ht,hf]
    _ = _ := by
      rw [hg,card_sdiff_of_subset h]
      have hh : (100:ℝ)^A.card = 100^(A.card-F.card)*100^F.card := by
        rw [← pow_add,Nat.sub_add_cancel (card_le_card h)]
      rw [div_pow,one_pow,hh,div_pow]
      field_simp

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
