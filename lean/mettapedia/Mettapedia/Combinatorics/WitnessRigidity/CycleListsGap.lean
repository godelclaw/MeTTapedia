import Mettapedia.Combinatorics.WitnessRigidity.CycleListsTurn

/-!
# A nonempty interval of unchanged lists between two differences
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleLists
open Finset DynamicCover Profile MenuForce ForestCut
open scoped Classical

variable {V : Type*} {p q l t : List V} {u v w : V} {x y z : V → Colour}
variable {a b c d e : Colour}

theorem Equal.ends (h : Equal x z (v::(p++w::q)))
    (nd : (v::(p++w::q)).Nodup) (diff : x w ≠ z w)
    (ok : RingRow x y (v::(p++w::q))) (same : ∀ i ∈ p, x i = z i) :
    ∀ i ∈ p, x i = y w := by
  have turn := CycleLists.rotate x y (v::p) (w::q)
  have e : Equal x z (w::(q++v::p)) :=
    Equal.rotate (p := v::p) (l := w::q) h
  have a : RingRow x y (w::(q++v::p)) := turn.mp ok
  have b : (w::(q++v::p)).Nodup :=
    List.nodup_append_comm.mp (show ((v::p)++w::q).Nodup from nd)
  have d : (w::(q++v::p).reverse).Nodup := by
    simpa only [List.nodup_cons,List.mem_reverse,List.nodup_reverse] using b
  have f := e.flip
  have g := (CycleLists.flip _ _ _ _).mpr a
  rw [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at d f g
  have goal := f.common d diff g (fun i hi => same i (List.mem_reverse.mp hi))
  exact fun i hi => goal i (List.mem_reverse.mpr hi)

theorem Equal.gap (h : Equal x z (v::(p++w::q)))
    (nd : (v::(p++w::q)).Nodup) (diff : x v ≠ z v) (other : x w ≠ z w)
    (ok : RingRow x y (v::(p++w::q))) (same : ∀ i ∈ p, x i = z i)
    (ne : p ≠ []) : False := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil p ne
  have start := h.common nd diff ok same
  have stop := h.ends nd other ok same
  have eq := (start i hi).symm.trans (stop i hi)
  obtain ⟨_,xw,xq⟩ := (split _ _ _ _ p w q).mp ok.2
  obtain ⟨_,zw,zq⟩ := (split _ _ _ _ p w q).mp ((h y).mp ok).2
  rcases xq.swing zq diff.symm with left | right
  · have ne' : z v ≠ y w := by rw [← eq]; exact ((h y).mp ok).1.symm
    exact h.blocked nd diff ((finish stop ne').join xw left.can)
  have ne' : x v ≠ y w := by rw [← eq]; exact ok.1.symm
  have stop' : ∀ j ∈ p, z j = y w := fun j hj => (same j hj).symm.trans (stop j hj)
  exact h.symm.blocked nd diff.symm ((finish stop' ne').join zw right.can)

theorem first {P : V → Prop} (has : ∃ i ∈ l, P i) :
    ∃ (p : List V) (w : V) (q : List V), l = p++w::q ∧ P w ∧ ∀ i ∈ p, ¬P i := by
  induction l with
  | nil => simp at has
  | cons v l ih =>
    by_cases h : P v
    · exact ⟨[],v,l,rfl,h,by simp⟩
    obtain ⟨i,hi,ok⟩ := has
    obtain ⟨p,w,q,eq,hw,no⟩ := ih ⟨i,(List.mem_cons.mp hi).resolve_left
      (by rintro rfl; contradiction),ok⟩
    exact ⟨v::p,w,q,by rw [eq,List.cons_append],hw,List.forall_mem_cons.mpr ⟨h,no⟩⟩

theorem Equal.neighbour (h : Equal x z (v::u::l)) (nd : (v::u::l).Nodup)
    (ev : (v::u::l).length % 2 = 0) (diff : x v ≠ z v)
    (ok : RingRow x y (v::u::l)) : x u ≠ z u := by
  intro eq
  by_cases has : ∃ i ∈ u::l, x i ≠ z i
  · obtain ⟨p,w,q,e,other,no⟩ := first has
    have ne : p ≠ [] := by
      rintro rfl
      have hw : u = w := (List.cons.inj e).1
      exact other (hw ▸ eq)
    rw [e] at h nd ok
    exact h.gap nd diff other ok (fun i hi => not_not.mp (no i hi)) ne
  push Not at has
  have start : ∀ i ∈ u::l, x i = y v := by
    apply forced ((h y).mp ok).1 ok.1 diff.symm (q := []) has
    · simpa using h.blocked nd diff
    simpa using h.symm.blocked nd diff.symm
  exact h.blocked nd diff (odd start ((h y).mp ok).1.symm (by
    simp only [List.length_cons] at ev ⊢
    omega))

end Mettapedia.Combinatorics.WitnessRigidity.CycleLists
