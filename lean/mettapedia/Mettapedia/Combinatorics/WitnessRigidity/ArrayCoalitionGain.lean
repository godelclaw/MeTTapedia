import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionCover

/-!
# Every cover admits a subset meeting each integral average bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

variable {I J K : Type} {S A B : Finset I} {T U F : Finset J} {R : I → J → Prop}
variable {u n m b k d t w p r l s q a g : ℕ}


theorem Hits.pivot (h : Hits A R T) (ht : T.Nonempty) (q : ℕ) :
    ∃ j ∈ T, (exposed A R {j}).card ≤ max (q*T.card-q) (A.card-(q+1)) := by
  let G (j : J) := A.filter fun i => R i j
  have ha : A ⊆ T.biUnion G := by
    intro i hi
    obtain ⟨j,hj,hij⟩ := h i hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,hij⟩⟩
  have hh' : A.card ≤ ∑ j ∈ T, (G j).card :=
    (card_le_card ha).trans card_biUnion_le
  obtain ⟨j,hj,hmax⟩ := T.exists_max_image (fun x => (G x).card) ht
  have he := hh'.trans (sum_le_sum hmax)
  rw [sum_const,smul_eq_mul] at he
  have hc := card_filter_add_card_filter_not (s := A) (fun i => R i j)
  change (G j).card + _ = _ at hc
  refine ⟨j,hj,?_⟩
  simp only [exposed,mem_singleton,forall_eq]
  rcases le_or_gt (G j).card q with hl|hl
  · have hh := Nat.mul_le_mul_right (T.card-1) hl
    rw [Nat.mul_sub_one,Nat.mul_sub_one,mul_comm (G j).card] at hh
    omega
  omega

theorem Hits.erase (h : Hits A R T) (j : J) :
    Hits (exposed A R {j}) R (T.erase j) := by
  intro i hi
  obtain ⟨hi,hh⟩ := mem_exposed.mp hi
  obtain ⟨x,hx,hix⟩ := h i hi
  refine ⟨x,mem_erase.mpr ⟨?_,hx⟩,hix⟩
  rintro rfl
  exact hh _ (mem_singleton_self _) hix

theorem after_one (A : Finset I) (R : I → J → Prop) (j : J) (F : Finset J) :
    exposed A R (insert j F) = exposed (exposed A R {j}) R F := by
  ext i
  simp [mem_exposed,and_assoc]

theorem Hits.trim (h : Hits A R T) (q t : ℕ) :
    ∃ F ⊆ T, F.card ≤ t ∧
      (exposed A R F).card ≤ max (q*T.card-q*t) (A.card-(q+1)*t) := by
  induction t generalizing A T with
  | zero => exact ⟨∅,empty_subset _,by simp [exposed]⟩
  | succ t ih =>
    by_cases ht : T.Nonempty
    · obtain ⟨j,hj,hc⟩ := h.pivot ht q
      obtain ⟨F,hF,hf,he⟩ := ih (h.erase j)
      rw [card_erase_of_mem hj,Nat.mul_sub_one] at he
      refine ⟨insert j F,insert_subset hj (hF.trans (erase_subset ..)),
        (card_insert_le ..).trans (by omega),?_⟩
      rw [after_one,Nat.mul_succ,Nat.mul_succ]
      have ht' : q*t ≤ (q+1)*t := Nat.mul_le_mul_right _ (by omega)
      omega
    have ha : A = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨j,hj,_⟩ := h i hi
      exact ht ⟨j,hj⟩
    exact ⟨∅,empty_subset _,by simp [ha,exposed]⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
