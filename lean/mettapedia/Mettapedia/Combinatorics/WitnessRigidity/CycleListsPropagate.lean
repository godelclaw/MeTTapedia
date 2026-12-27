import Mettapedia.Combinatorics.WitnessRigidity.CycleListsSwap

/-!
# Propagating a difference all the way around an even cycle
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleLists
open Finset DynamicCover Profile MenuForce ForestCut
open scoped Classical

variable {V : Type*} {p q l t : List V} {u v w : V} {x y z : V → Colour}
variable {a b c d e : Colour}

theorem Equal.follow (h : Equal x z (v::(l++w::p))) (nd : (v::(l++w::p)).Nodup)
    (ev : (v::(l++w::p)).length % 2 = 0) (diff : x v ≠ z v)
    (ok : RingRow x y (v::(l++w::p))) : Arc x z (z v) l (z w) := by
  induction l generalizing v p with
  | nil => exact h.distinct nd diff (h.neighbour nd ev diff ok) ok
  | cons u l ih =>
    rw [List.cons_append] at h nd ev ok
    have next := h.neighbour nd ev diff ok
    refine ⟨next.symm,h.distinct nd diff next ok,?_⟩
    have r : Equal x z ((u::(l++w::p))++[v]) :=
      Equal.rotate (p := [v]) (l := u::(l++w::p)) h
    have d := List.nodup_append_comm.mp (show ([v]++u::(l++w::p)).Nodup from nd)
    have g := (turn _ _ _ _).mp ok
    rw [List.cons_append,List.append_assoc,List.cons_append] at r d g
    apply ih r d _ next g
    simp only [List.length_cons,List.length_append,List.length_nil] at ev ⊢
    omega

theorem Equal.head (h : Equal x z (v::l)) (nd : (v::l).Nodup)
    (ev : (v::l).length % 2 = 0) (ok : RingRow x y (v::l)) : x v = z v := by
  by_contra diff
  cases l with
  | nil => simp at ev
  | cons u l =>
    have next := h.neighbour nd ev diff ok
    have ht : Equal x z (u::(l++[v])) :=
      Equal.rotate (p := [v]) (l := u::l) h
    have nt : (u::(l++[v])).Nodup :=
      List.nodup_append_comm.mp (show ([v]++u::l).Nodup from nd)
    have et : (u::(l++[v])).length % 2 = 0 := by simpa using ev
    have arc := ht.follow nt et next ((turn _ _ _ _).mp ok)
    have opposite : RingRow x z (v::u::l) :=
      ⟨Ne.symm diff,next.symm,h.distinct nd diff next ok,arc⟩
    exact ((h z).mp opposite).1 rfl

theorem Equal.exactly (h : Equal x z l) (nd : l.Nodup) (ev : l.length % 2 = 0)
    (ok : RingRow x y l) (v) (hv : v ∈ l) : x v = z v := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hv
  have et : ((v::q)++p).length % 2 = 0 := by
    simp only [List.length_append,List.length_cons] at ev ⊢
    omega
  exact h.rotate.head (List.nodup_append_comm.mp nd) et ((CycleLists.rotate x y p _).mp ok)

theorem nonempty (x : V → Colour) (nd : l.Nodup) (ev : l.length % 2 = 0) :
    ∃ y, RingRow x y l := by
  cases l with
  | nil => exact ⟨x,trivial⟩
  | cons v l =>
    by_contra no
    have bad (c : Colour) (ne : c ≠ x v) : ¬Can x c l c := by
      intro h
      obtain ⟨y,_,good⟩ := ring_of_can nd ne h
      exact no ⟨y,good⟩
    obtain ⟨a,ha,_⟩ := third (x v) (x v)
    obtain ⟨b,hb,diff⟩ := third (x v) a
    have same := forced (p := l) (q := []) ha.symm hb.symm diff (x := x) (z := x)
      (fun _ _ => rfl) (by rw [List.append_nil]; exact bad a ha)
      (by rw [List.append_nil]; exact bad b hb)
    exact bad a ha (odd same ha (by rw [List.length_cons] at ev; omega))

end Mettapedia.Combinatorics.WitnessRigidity.CycleLists
