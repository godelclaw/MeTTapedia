import Mettapedia.Combinatorics.WitnessRigidity.RepeatChainPrice

/-!
# Small alphabets, split-specific orders and an order-sensitive price
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Finset
open scoped Classical

variable {A : Type*}

noncomputable section

theorem impossible [IsEmpty A] (s : List A) : ¬universal s := by
  intro w
  obtain ⟨i,_⟩ := List.exists_mem_of_ne_nil s (criterion.mp (w (fun _ => true))).2.1
  exact isEmptyElim i

variable [Fintype A]

theorem cover_length {s : List A} (h : covers s) : Fintype.card A ≤ s.length := by
  have e : s.toFinset = univ := by ext; simp [h _]
  rw [← card_univ,← e]
  exact List.toFinset_card_le s

theorem small [Nonempty A] {s : List A} (k : Fintype.card A ≤ 3) :
    universal s ↔ covers s := by
  refine ⟨fun w => (criterion.mp (w (fun _ => true))).1,fun c o => ?_⟩
  have p := Fintype.card_pos (α := A)
  have l := cover_length c
  exact thin c (by rintro rfl; simp at l) (fun h => by have := wide_size h; omega)

theorem minimum_small [Nonempty A] (k : Fintype.card A ≤ 3) :
    IsLeast {n | ∃ s : List A, universal s ∧ s.length = n} (Fintype.card A) := by
  refine ⟨⟨univ.toList,(small k).mpr (fun i => by simp),by simp⟩,?_⟩
  rintro _ ⟨s,w,rfl⟩
  exact cover_length ((small k).mp w)

theorem one_split [Nonempty A] (o : A → Bool) :
    IsLeast {n | ∃ s : List A, works o s ∧ s.length = n} (Fintype.card A) := by
  let T := univ.filter (fun i => o i = true)
  have b : cut o (T.toList ++ Tᶜ.toList) := by
    refine ⟨true,_,_,rfl,?_,?_⟩ <;> intro j e <;> simp [T,e]
  have low : #T ≤ Fintype.card A := card_le_univ _
  refine ⟨⟨_,ordered b,by simp only [List.length_append,length_toList,card_compl]; omega⟩,?_⟩
  rintro _ ⟨s,w,rfl⟩
  exact cover_length (criterion.mp w).1

/-- A rebate after the shortest length invalidates the budget reduction. -/
theorem rebate (k : 4 ≤ Fintype.card A) :
    ∃ C : List A → ℕ, (∃ s, universal s ∧ C s = 0) ∧ ∀ t, core t → C t = 1 := by
  let C := fun t : List A => if t.length = 2 * Fintype.card A - 2 then 1 else 0
  obtain ⟨s,w,e⟩ := (minimum k).1
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card A by omega)
  refine ⟨C,⟨i :: s,w.expand ((List.Sublist.refl _).cons i),?_⟩,fun t h => by simp [C,h.size]⟩
  simp [C,e]

end

end Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
