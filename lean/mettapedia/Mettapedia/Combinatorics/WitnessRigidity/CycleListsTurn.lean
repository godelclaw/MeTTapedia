import Mettapedia.Combinatorics.WitnessRigidity.CycleListsBlocked

/-!
# Closing an interval and moving the cut
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleLists
open Finset DynamicCover Profile MenuForce ForestCut
open scoped Classical

variable {V : Type*} {p q l t : List V} {u v w : V} {x y z : V → Colour}
variable {a b c d e : Colour}

def RingRow (x y : V → Colour) : List V → Prop
  | [] => True
  | v::l => y v ≠ x v ∧ Arc x y (y v) l (y v)

def Equal (x z : V → Colour) (l : List V) :=
  ∀ y, RingRow x y l ↔ RingRow z y l

theorem Arc.reverse (h : Arc x y a l b) : Arc x y b l.reverse a := by
  induction l generalizing a with
  | nil => exact Ne.symm h
  | cons v l ih =>
    rw [Arc] at h
    rw [List.reverse_cons,split]
    exact ⟨ih h.2.2,h.1,h.2.1.symm⟩

theorem flip (x y : V → Colour) (v : V) (l : List V) :
    RingRow x y (v::l.reverse) ↔ RingRow x y (v::l) := by
  rw [RingRow,RingRow]
  exact and_congr_right fun _ => ⟨fun h => by simpa using h.reverse,Arc.reverse⟩

theorem turn (x y : V → Colour) (v : V) (l : List V) :
    RingRow x y (v::l) ↔ RingRow x y (l++[v]) := by
  cases l with
  | nil => rfl
  | cons i l =>
    rw [RingRow,Arc,List.cons_append,RingRow,split,Arc]
    tauto

theorem rotate (x y : V → Colour) (p l : List V) :
    RingRow x y (p++l) ↔ RingRow x y (l++p) := by
  induction p generalizing l with
  | nil => simp
  | cons v p ih =>
    rw [List.cons_append,turn,List.append_assoc,ih,List.append_assoc,List.singleton_append]

theorem Equal.rotate (h : Equal x z (p++l)) : Equal x z (l++p) := by
  intro y
  rw [CycleLists.rotate,CycleLists.rotate z]
  exact h y

theorem Equal.flip (h : Equal x z (v::l)) : Equal x z (v::l.reverse) := by
  intro y
  rw [CycleLists.flip,CycleLists.flip]
  exact h y

theorem ring_of_can (nd : (v::l).Nodup) (ok : a ≠ x v) (h : Can x a l a) :
    ∃ y, y v = a ∧ RingRow x y (v::l) := by
  obtain ⟨y,hy⟩ := h.realize (List.nodup_cons.mp nd).2
  refine ⟨Function.update y v a,Function.update_self _ _ _,?_⟩
  rw [RingRow,Function.update_self]
  refine ⟨ok,hy.change ?_⟩
  exact fun i hi => Function.update_of_ne (by rintro rfl; exact (List.nodup_cons.mp nd).1 hi) _ _

theorem Equal.blocked (h : Equal x z (v::l)) (nd : (v::l).Nodup) (diff : x v ≠ z v) :
    ¬Can x (z v) l (z v) := by
  intro can
  obtain ⟨y,e,ok⟩ := ring_of_can nd diff.symm can
  exact ((h y).mp ok).1 e

theorem Equal.symm (h : Equal x z l) : Equal z x l := fun y => (h y).symm

theorem Equal.common (h : Equal x z (v::(p++q))) (nd : (v::(p++q)).Nodup)
    (diff : x v ≠ z v) (ok : RingRow x y (v::(p++q))) (same : ∀ i ∈ p, x i = z i) :
    ∀ i ∈ p, x i = y v :=
  forced ((h y).mp ok).1 ok.1 diff.symm same (h.blocked nd diff) (h.symm.blocked nd diff.symm)

end Mettapedia.Combinatorics.WitnessRigidity.CycleLists
