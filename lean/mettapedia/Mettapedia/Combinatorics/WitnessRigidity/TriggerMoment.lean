import Mettapedia.Combinatorics.WitnessRigidity.TriggerMasks

/-!
# Counting missed labels at arbitrary nonnegative integer weights
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

variable {E K : Type} [Fintype E] {r g : ℕ}

theorem expansion (m : Finset E) (w : E → ℕ) :
    (∏ i ∈ m, (1+w i)) = ∑ U : Finset E, if U ⊆ m then ∏ i ∈ U, w i else 0 := by
  rw [← sum_filter,show univ.filter (fun U => U ⊆ m) = m.powerset by ext; simp,prod_one_add]

theorem weighted (F : Column E r) (w : E → ℕ) :
    (∑ a, ∏ i ∈ missing F a, (1+w i)) ≤ ∏ i, (w i*2^r+3^r) := by
  simp_rw [expansion]
  rw [sum_comm,Fintype.prod_add]
  refine sum_le_sum fun U _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul,prod_mul_distrib,prod_const,prod_const,
    card_compl,mul_assoc,mul_comm (∏ i ∈ U, w i)]
  exact Nat.mul_le_mul_right _ (lacks_card F U)

theorem moment (F : Column E r) (w : ℕ) :
    (∑ a, (1+w)^(missing F a).card) ≤ (w*2^r+3^r)^Fintype.card E := by
  simpa only [prod_const,card_univ] using weighted F (fun _ => w)

theorem room [Fintype K] (F : K → Column E r) {w : ℕ}
    (h : Fintype.card K * (w*2^r + 3^r)^Fintype.card E <
      (3^r)^Fintype.card E * (1+w)^g) :
    ∃ a : Setting E r, ∀ k, (missing (F k) a).card < g := by
  by_contra! hn
  have hh (a) (_ : a ∈ univ) :
      (1+w)^g ≤ ∑ k, (1+w)^(missing (F k) a).card := by
    obtain ⟨k,hk⟩ := hn a
    refine (Nat.pow_le_pow_right (by omega : 0 < 1+w) hk).trans ?_
    exact single_le_sum (f := fun j => (1+w)^(missing (F j) a).card)
      (fun _ _ => Nat.zero_le _) (mem_univ k)
  have he := sum_le_sum (s := univ) hh
  have ht := sum_le_sum (s := univ) fun k _ => moment (F k) w
  rw [sum_comm] at he
  have heq : Fintype.card (Setting E r) = (3^r)^Fintype.card E := by
    simp [Setting,Site,← pow_mul,mul_comm]
  apply h.not_ge
  simpa only [sum_const,card_univ,smul_eq_mul,heq] using he.trans ht

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
