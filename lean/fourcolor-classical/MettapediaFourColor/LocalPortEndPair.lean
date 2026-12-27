import MettapediaFourColor.LocalPortEndSmall

/-!
# Automatic supply at up to two large vertices

The pins can be adjacent. Give them different names in that case.
They cannot then have a common neighbour. Otherwise one name suffices.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : V → Prop} {x y z a b c : V} {t : V → Fin 3}

def pins (H : V → Prop) : Finset V := Finset.univ.filter H

theorem mem_pins : x ∈ pins H ↔ H x := by simp [pins]

theorem many (ma : H a) (mb : H b) (mc : H c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    3 ≤ (pins H).card := by
  classical
  have inc : ({a,b,c} : Finset V) ⊆ pins H := by
    simp [Finset.insert_subset_iff,mem_pins,ma,mb,mc]
  simpa [ab,ac,bc] using Finset.card_le_card inc

theorem two_pins (short : ShortFree G) (few : (pins H).card ≤ 2) :
    ∃ t, Pins G H t := by
  by_cases pair : ∃ a b, H a ∧ H b ∧ G.Adj a b
  · obtain ⟨i,j,mi,mj,e⟩ := pair
    have choices (v) (mv : H v) : v = i ∨ v = j := by
      by_cases d : v = i
      · exact Or.inl d
      by_cases f : v = j
      · exact Or.inr f
      have := many mv mi mj d f e.ne
      omega
    let q := fun v => if v = i ∨ (¬ H v ∧ G.Adj v i) then (1 : Fin 3) else 0
    have qi : q i = 1 := by simp [q]
    have qj : q j = 0 := by simp [q,mj,e.ne.symm]
    refine ⟨q,?_,?_⟩
    · intro a b ha hb h
      rcases choices a ha with rfl|rfl <;> rcases choices b hb with rfl|rfl
      · exact (h.ne rfl).elim
      · rw [qi,qj]; decide
      · rw [qj,qi]; decide
      exact (h.ne rfl).elim
    intro x y hx hy xy
    rcases choices y hy with rfl|rfl
    · rw [qi]
      exact ite_eq_left (Or.inr ⟨hx,xy⟩)
    rw [qj]
    exact ite_eq_right (not_or.mpr ⟨fun h : x = i => hx (h.symm ▸ mi),
      fun h => short.three h.2 xy e⟩)
  exact ⟨fun _ => 0,fun _ _ i j e => (pair ⟨_,_,i,j,e⟩).elim,fun _ _ _ _ _ => rfl⟩

theorem pair_colour (s : Small G H) (short : ShortFree G) (few : (pins H).card ≤ 2) :
    G.Colorable 3 := by
  obtain ⟨t,p⟩ := two_pins short few
  have ext := fill_pins s short p (by
    intro _ _ _ _ _ _ w _ _
    have := many w.first w.second w.third w.ab w.ac w.bc
    omega)
  exact ⟨ext.choose⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
