import MettapediaFourColor.LocalPortSevenMoves

/-!
# With at most three visited positions no closest pair is possible

The two tests of the adjacent pair force two more positions in
disjoint sets. At distance two, each of the two words forces a
different extra position or an adjacent pair. The two words force
one another. The argument repeats at distance three.
-/
namespace FourColor.Augment.Local.Port.Dual.Seven
open Mettapedia.GraphTheory.FourColor RimWord Port.Dual.Cycle
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
set_option backward.isDefEq.respectTransparency false

def Seen (X : W → Prop) (i : I) := ∃ w, X w ∧ freeAt w i

structure Short (X : W → Prop) : Prop where
  bound : ∀ i j k l, Seen X i → Seen X j → Seen X k → Seen X l →
    ({i,j,k,l} : Finset I).card ≤ 3
  reply : ∀ {w a i P}, X w → ask w a i P → ∃ v, X v ∧ P v
  full : ∀ {w}, X w → Full w

namespace Short
variable {X : W → Prop} (h : Short X)
include h

theorem no_near (x : X near) : False := by
  obtain ⟨r,y,t⟩ := h.reply x near_left
  obtain ⟨s,z,v⟩ := h.reply x near_right
  have b := h.bound 0 1
  have z₀ : Seen X 0 := ⟨near,x,0,by decide +kernel⟩
  have z₁ : Seen X 1 := ⟨near,x,A,by decide +kernel⟩
  rcases t with ht|ht <;> rcases v with hv|hv
  all_goals
    have low := b _ _ z₀ z₁ ⟨_,y,ht⟩ ⟨_,z,hv⟩
    revert low
    decide +kernel

theorem no_mid (x : X mid₁ ∨ X mid₂) (prev : ∀ v, X v → ¬tandem v 1) : False := by
  have both : X mid₁ ∧ X mid₂ := by
    rcases x with x|x
    · obtain ⟨v,y,e⟩ := h.reply x mid_turn.1
      exact ⟨x,funext (e.resolve_right (not_not.mpr (h.full y))) ▸ y⟩
    obtain ⟨v,y,e⟩ := h.reply x mid_turn.2
    exact ⟨funext (e.resolve_right (not_not.mpr (h.full y))) ▸ y,x⟩
  obtain ⟨r,y,t⟩ := h.reply both.1 mid_left
  obtain ⟨s,z,v⟩ := h.reply both.2 mid_right
  have low := h.bound 0 2 4 5 ⟨_,both.1,0,by decide +kernel⟩ ⟨_,both.1,B,by decide +kernel⟩
    ⟨_,y,t.resolve_right (prev _ y)⟩ ⟨_,z,v.resolve_right (prev _ z)⟩
  revert low
  decide +kernel

theorem no_far (x : X far₁ ∨ X far₂) (prev : ∀ v, X v → ¬tandem v 1 ∧ ¬tandem v 2) :
    False := by
  have both : X far₁ ∧ X far₂ := by
    rcases x with x|x
    · obtain ⟨v,y,e⟩ := h.reply x far_turn.1
      exact ⟨x,funext (e.resolve_right (not_not.mpr (h.full y))) ▸ y⟩
    obtain ⟨v,y,e⟩ := h.reply x far_turn.2
    exact ⟨funext (e.resolve_right (not_not.mpr (h.full y))) ▸ y,x⟩
  obtain ⟨r,y,t⟩ := h.reply both.1 far_left
  obtain ⟨s,z,v⟩ := h.reply both.2 far_right
  have low := h.bound 0 3 4 6 ⟨_,both.1,0,by decide +kernel⟩ ⟨_,both.1,C,by decide +kernel⟩
    ⟨_,y,t.resolve_right (not_or.mpr (prev _ y))⟩ ⟨_,z,v.resolve_right (not_or.mpr (prev _ z))⟩
  revert low
  decide +kernel

end Short

end FourColor.Augment.Local.Port.Dual.Seven
