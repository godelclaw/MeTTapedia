import MettapediaFourColor.LocalPortFreezeComponent

/-!
# A single switch reaching from the seam to the last level
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

namespace Plan

variable (a : Plan c) {i : I} {s : Bool}

def start (s : Bool) (i : I) (m : i ∈ c.marked) : Plan c where
  swap t k := if s = t ∧ i = k then true else a.swap t k
  lift := a.lift
  selected := by
    intro t k
    split
    · next d => exact fun _ => d.2 ▸ m
    exact a.selected _ _
  ready := by
    intro j e
    split
    · rfl
    exact a.ready j e

def finish (i : I) (e : a.swap true i = true) : Plan c where
  swap := a.swap
  lift k := if i = k then true else a.lift k
  selected := a.selected
  ready := by
    intro j
    split
    · next f => exact fun _ => f ▸ e
    exact a.ready j

omit [Fintype I] [DecidableEq I] in
theorem old_tip (e : a.swap s i = false) (j : Fin (h + 1)) :
    a.paint h (ring s j (i,true)) = shade s (parity j.val) true false := by
  simp [paint,e]

omit [Fintype I] in
theorem at_tip (m : i ∈ c.marked) (e : a.swap s i = false) (j : Fin (h + 1)) :
    a.paint h (ring s j (i,true)) ≠ (a.start s i m).paint h (ring s j (i,true)) ∧
    (a.start s i m).paint h (ring s j (i,true)) =
      a.paint h (ring s j (i,true)) + change s := by
  rw [a.old_tip e]
  have x : (a.start s i m).paint h (ring s j (i,true)) = shade s (parity j.val) true true := by
    simp [paint,start]
  rw [x]
  exact ⟨(changes _ _ _).mpr rfl,(reaches_tip _ _).1.symm⟩

theorem column (e : a.swap s i = false) (j : Fin (h + 1)) :
    (chains (c.opened h) (a.paint h) (change s)).Reachable (tip s i) (ring s j (i,true)) := by
  induction j using Fin.induction with
  | zero => exact .rfl
  | succ j ih =>
    apply ih.trans
    apply SimpleGraph.Adj.reachable
    refine ⟨⟨vertical _ _ _,.inl trivial⟩,?_⟩
    rw [a.old_tip e,a.old_tip e,Fin.val_castSucc,Fin.val_succ,parity_succ]
    exact (reaches_tip _ _).2

omit [Fintype I] in
theorem which (m : i ∈ c.marked) (x : V)
    (diff : a.paint h x ≠ (a.start s i m).paint h x) :
    (∃ j, x = ring s j (i,true)) ∨ s = false ∧ x = centre false i m := by
  cases x with
  | pole t => exact (diff rfl).elim
  | ring t j v =>
    rcases v with ⟨l,_|_⟩
    · exact (diff rfl).elim
    by_cases g : s = t ∧ i = l
    · exact .inl ⟨j,by rw [g.1,g.2]⟩
    exact (diff (by simp only [paint,start,ite_eq_right g])).elim
  | centre t l b =>
    cases t
    · by_cases g : s = false ∧ i = l
      · exact .inr ⟨g.1,by obtain ⟨_,rfl⟩ := g; rfl⟩
      exact (diff (by simp only [paint,settled,start,ite_eq_right g])).elim
    exact (diff rfl).elim

theorem first (m : i ∈ c.marked) (e : a.swap s i = false) (h : ℕ) :
    Step (c.opened h) (a.paint h) ((a.start s i m).paint h) := by
  refine one_move (a.start s i m |>.prepared h) (a := change s) (by cases s <;> decide)
    (a.at_tip m e 0).1 ?_
  intro x diff
  rcases a.which m x diff with ⟨j,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨a.column e j,(a.at_tip m e j).2⟩
  refine ⟨SimpleGraph.Adj.reachable ?_,?_⟩
  · refine ⟨⟨(meets false i m).symm,.inl trivial⟩,?_⟩
    rw [a.old_tip e]
    simp [paint,settled,e]
    rfl
  simp [paint,settled,start,e]
  rfl

end Plan

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
