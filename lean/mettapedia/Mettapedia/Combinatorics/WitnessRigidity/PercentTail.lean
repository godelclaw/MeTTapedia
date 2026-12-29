import Mettapedia.Combinatorics.WitnessRigidity.PercentReveal

/-!
# Revealing all compulsory entries and most of a disjoint test set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {J : Type*} {A F E T : Finset J} {i : J}

variable [Fintype J]

theorem ticket_miss (h : F ⊆ A) (hi : i ∈ A) (hn : i ∉ F) :
    (∑ T : Finset J, if F ⊆ T ∧ i ∉ T then ticket A T else 0) =
      (99/100:ℝ)^F.card / 100 := by
  have hh : insert i F ⊆ A := insert_subset hi h
  have he := ticket_total hh
  rw [card_insert_of_notMem hn,pow_succ] at he
  have ht := ticket_total h
  have hu : (∑ T : Finset J, if F ⊆ T ∧ i ∉ T then ticket A T else 0) +
      (∑ T : Finset J, if insert i F ⊆ T then ticket A T else 0) =
      ∑ T : Finset J, if F ⊆ T then ticket A T else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro T _
    by_cases ha : F ⊆ T <;> by_cases hb : i ∈ T <;> simp [insert_subset_iff,ha,hb]
  linarith

theorem ticket_mean (h : F ⊆ A) (he : E ⊆ A) (hd : Disjoint E F) :
    (∑ T : Finset J, (if F ⊆ T then ticket A T else 0) * (E \ T).card) =
      E.card * ((99/100:ℝ)^F.card / 100) := by
  have hh (T : Finset J) :
      (if F ⊆ T then ticket A T else 0) * (E \ T).card =
      ∑ i ∈ E, if F ⊆ T ∧ i ∉ T then ticket A T else 0 := by
    by_cases hf : F ⊆ T
    · have hq : E.filter (fun i => i ∉ T) = E \ T := by ext;simp
      simp only [hf,true_and,ite_true,← sum_filter,hq,sum_const,nsmul_eq_mul,mul_comm]
    · simp [hf]
  simp_rw [hh]
  rw [sum_comm]
  exact (sum_congr rfl (fun i hi => ticket_miss h (he hi) (disjoint_left.mp hd hi))).trans
    (by rw [sum_const,nsmul_eq_mul])

def adequate (F E T : Finset J) := F ⊆ T ∧ 50 * (E \ T).card ≤ E.card

theorem many_adequate (h : F ⊆ A) (he : E ⊆ A) (hd : Disjoint E F) :
    (99/100:ℝ)^F.card / 2 ≤ ∑ T : Finset J, if adequate F E T then ticket A T else 0 := by
  by_cases hn : E.card = 0
  · have hh (T) : adequate F E T ↔ F ⊆ T := by
      simp [adequate,card_eq_zero.mp hn]
    simp_rw [hh]
    rw [ticket_total h]
    exact half_le_self (by positivity)
  have he' : (0:ℝ) < E.card := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply le_of_mul_le_mul_left _ he'
  have hu (T : Finset J) :
      (E.card : ℝ) * (if F ⊆ T then ticket A T else 0) ≤
        E.card * (if adequate F E T then ticket A T else 0) +
        50 * ((if F ⊆ T then ticket A T else 0) * (E \ T).card) := by
    have := ticket_nonneg A T
    by_cases hf : F ⊆ T
    · by_cases hg : 50 * (E \ T).card ≤ E.card
      · simp only [adequate,hf,hg,ite_true,and_self]
        exact le_add_of_nonneg_right (by positivity)
      · have ht : (E.card : ℝ) ≤ 50 * (E \ T).card := by exact_mod_cast (not_le.mp hg).le
        simp only [adequate,hf,hg,ite_true,and_false,ite_false,mul_zero,zero_add]
        linarith [mul_le_mul_of_nonneg_right ht this]
    · simp [adequate,hf]
  have hv := sum_le_sum (s := univ) (fun T _ => hu T)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,ticket_total h,ticket_mean h he hd] at hv
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
