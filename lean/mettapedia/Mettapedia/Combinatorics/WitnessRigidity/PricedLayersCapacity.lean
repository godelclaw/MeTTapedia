import Mettapedia.Combinatorics.WitnessRigidity.PricedLayersIntegral

/-!
# An ambiguity bound using the original price order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
open Finset
open scoped Classical

noncomputable section

variable {W X P : Type*} [Preorder P]
variable {R : W → X → Prop} {p : W → X → P} {S T : Finset W}

variable {L : List (Finset W)} {w : W → ℕ} {b : ℕ}

theorem count_pieces (A T : Finset W) :
    ∑ y ∈ A, piece T (1:ℕ) y = (A ∩ T).card := by
  have he : A.filter (fun y => y ∈ T) = A ∩ T := by ext; simp
  simp only [piece,← sum_filter,he,sum_const,smul_eq_mul,mul_one]

theorem total (A : Finset W) (L : List (Finset W)) :
    ∑ y ∈ A, uses L y = (L.map (fun T => (A ∩ T).card)).sum := by
  induction L with
  | nil => simp [uses]
  | cons T L ih =>
    have he (y) : uses (T::L) y = piece T 1 y + uses L y := rfl
    simp_rw [he,sum_add_distrib,ih,count_pieces]
    rfl

theorem capacity (h : ∀ T ∈ L, T ⊆ S ∧ Private R p T) :
    ∑ y ∈ S, uses L y ≤ L.length * width R p S := by
  rw [total]
  induction L with
  | nil => simp
  | cons T L ih =>
    obtain ⟨ht,hp⟩ := h T List.mem_cons_self
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun U hu => h U (List.mem_cons_of_mem _ hu)))
      ((card_le_card inter_subset_right).trans (card_le_width ht hp))

theorem bound (hw : Positive w S) (h : Light R p S w b) :
    ∑ y ∈ S, w y ≤ b * width R p S := by
  obtain ⟨L,hl,hh,_,he⟩ := integral hw h
  have hu (z) (hz : z ∈ S) : w z = uses L z := by simp [he,piece,hz]
  rw [sum_congr rfl hu]
  exact (capacity hh).trans (Nat.mul_le_mul_right _ hl)

theorem ambiguous (h : ∀ y ∈ S, ∃ x, R y x ∧ (test R p S x (p y x)).card ≤ b) :
    S.card ≤ b * width R p S := by
  have hl : Light R p S (fun _ => 1) b := by simpa [Light] using h
  simpa using bound (fun _ _ => Nat.zero_lt_one) hl

end

end Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
