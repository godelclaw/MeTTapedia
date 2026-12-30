import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadRound

/-!
# A finite sequence of independent masks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


variable [NeZero b] {f g : J → Fin b}

variable [Fintype J]

abbrev History (t b : ℕ) (J : Type) := Fin t → J → Fin b

def visible (χ : History t b J) := univ.filter fun x => ∃ j, χ j x = 0

theorem mem_visible {χ : History t b J} : x ∈ visible χ ↔ ∃ j, χ j x = 0 := by
  simp [visible]

theorem visible_cons (f : J → Fin b) (χ : History t b J) :
    visible (Fin.cons f χ) = mask f ∪ visible χ := by
  ext x
  simp only [mem_visible,mem_union,mask,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩
    cases j using Fin.cases with
    | zero => exact .inl (by simpa using hj)
    | succ i => exact .inr ⟨i,by simpa using hj⟩
  rintro (hh|⟨j,hj⟩)
  · exact ⟨0,by simpa using hh⟩
  exact ⟨j.succ,by simpa using hj⟩

def wins (G : Finset I) (Z : I → Finset J) (U : Finset J) (t b : ℕ) [NeZero b] :=
  univ.filter fun χ : History t b J => Fits G Z (U ∪ visible χ)

theorem wins_succ (G : Finset I) (Z : I → Finset J) (U : Finset J) (t : ℕ) :
    (wins G Z U (t+1) b).card =
      ∑ f : J → Fin b, (wins G Z (U ∪ mask f) t b).card := by
  simp_rw [wins,card_filter]
  rw [← Fintype.sum_prod_type']
  let e := Fin.consEquiv (n := t) (fun _ => J → Fin b)
  symm
  apply Fintype.sum_equiv e
  intro z
  change _ = if Fits G Z (U ∪ visible (Fin.cons z.1 z.2)) then 1 else 0
  rw [visible_cons,← union_assoc]

omit [NeZero b] [Fintype J] in
theorem history_count (t b : ℕ) (J : Type) [Fintype J] :
    Fintype.card (History (t+1) b J) =
      Fintype.card (J → Fin b) * Fintype.card (History t b J) := by
  simp [History,pow_succ,mul_comm]

theorem Residual.zero_rank (h : Residual G Z A F U 0) (hn : A.Nonempty) (t : ℕ) :
    (wins G Z U t b).card = Fintype.card (History t b J) := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj,hs⟩ := h.covers i hi
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero (h.rank _ hi)),union_empty] at hs
  rw [wins,filter_true_of_mem (by exact fun _ _ => ⟨j,hj,hs.trans subset_union_left⟩),
    card_univ]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
