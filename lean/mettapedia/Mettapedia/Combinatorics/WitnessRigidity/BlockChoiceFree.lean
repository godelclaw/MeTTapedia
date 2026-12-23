import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceOrder

/-!
# List budget for an input-independent answer
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]
variable {k d : ℕ}
variable {s : Finset (Site J B)}
/-- A fixed list contains a whole block and one representative from every other block. -/
theorem free [Nonempty J] [Nonempty B] (hk : Fintype.card J + Fintype.card B ≤ k + 1) :
    Enough (∅ : Finset (Site J B)) k := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨b⟩ := ‹Nonempty B›
  let l := ({j} ×ˢ (univ : Finset B)) ∪ ((univ.erase j) ×ˢ {b})
  have hs : l.card ≤ k := by
    refine (card_union_le ..).trans ?_
    have hj : 0 < Fintype.card J := Fintype.card_pos
    simp
    omega
  apply both hs
  · intro i _
    by_cases h : i = j
    · exact ⟨b,mem_union_left _ (by simp [h])⟩
    exact ⟨b,mem_union_right _ (by simp [h])⟩
  exact ⟨j,⟨b,mem_union_left _ (by simp)⟩,fun a _ => mem_union_left _ (by simp)⟩

omit [Fintype J] [Fintype B] in
theorem sufficient (he : Enough s k) (hd : s.card ≤ d) :
    Affordable J B k d := by
  obtain ⟨q,hq,hl⟩ := ordered (l := s.toList) (by simpa using enough he)
  exact ⟨q,fun x hx => ⟨(hq x hx).2,(hq x hx).1,by simpa [hl] using hd⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
