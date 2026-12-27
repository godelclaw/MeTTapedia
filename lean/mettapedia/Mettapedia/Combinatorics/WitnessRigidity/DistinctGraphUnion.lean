import Mettapedia.Combinatorics.WitnessRigidity.DistinctGraphExact

/-!
# Combining disjoint components
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DistinctGraph
open Finset DynamicCover Profile MenuForce ForestCut CycleLists
open scoped Classical

variable {V : Type*} {E F : V → V → Prop} {s t : Finset V}
variable {u v w : V} {x y z : V → Colour}

def Apart (E : V → V → Prop) (s t : Finset V) :=
  Disjoint s t ∧ ∀ i ∈ s, ∀ j ∈ t, ¬E i j

variable (sym : Std.Symm E)
include sym

theorem Apart.flip (h : Apart E s t) : Apart E t s :=
  ⟨h.1.symm,fun _ hj _ hi e => h.2 _ hi _ hj (sym.symm _ _ e)⟩

theorem Test.combine (a : Test E s x y) (b : Test E t x z)
    (h : Apart E s t) (w : V → Colour)
    (left : ∀ i ∈ s, w i = y i) (right : ∀ i ∈ t, w i = z i) :
    Test E (s ∪ t) x w := by
  have f := a.change left
  have g := b.change right
  constructor
  · intro i hi j hj e
    rcases mem_union.mp hi with a | b <;> rcases mem_union.mp hj with c | d
    · exact f.1 _ a _ c e
    · exact False.elim (h.2 _ a _ d e)
    · exact False.elim (h.2 _ c _ b (sym.symm _ _ e))
    exact g.1 _ b _ d e
  intro i hi
  exact (mem_union.mp hi).elim (f.2 i) (g.2 i)

theorem Test.paste (a : Test E s x y) (b : Test E t x z) (h : Apart E s t) :
    ∃ w, Test E (s ∪ t) x w ∧ ∀ i ∈ s, w i = y i := by
  let w := fun i => if i ∈ s then y i else z i
  have left (i) (hi : i ∈ s) : w i = y i := by simp [w,hi]
  exact ⟨w,a.combine sym b h w left (fun i hi => by
    simp [w,disjoint_right.mp h.1 hi]),left⟩

theorem Exact.side (a : Exact E s) (b : Exact E t) (h : Apart E s t)
    (same : ∀ y, Test E (s ∪ t) x y ↔ Test E (s ∪ t) z y) : Same x z s := by
  have aux (c d : V → Colour) (le : ∀ y, Test E (s ∪ t) c y → Test E (s ∪ t) d y)
      (y) (hy : Test E s c y) : Test E s d y := by
    obtain ⟨u,hu⟩ := b.live c
    obtain ⟨w,ok,eq⟩ := hy.paste sym hu h
    exact ((le w ok).mono subset_union_left).change fun i hi => (eq i hi).symm
  exact a.separate x z fun y =>
    ⟨aux x z (fun _ => (same _).mp) y,aux z x (fun _ => (same _).mpr) y⟩

theorem Exact.union (a : Exact E s) (b : Exact E t) (h : Apart E s t) :
    Exact E (s ∪ t) := by
  constructor
  · intro x
    obtain ⟨y,hy⟩ := a.live x
    obtain ⟨z,hz⟩ := b.live x
    obtain ⟨w,hw,_⟩ := hy.paste sym hz h
    exact ⟨w,hw⟩
  intro x z same i hi
  rcases mem_union.mp hi with left | right
  · exact a.side sym b h same i left
  rw [union_comm] at same
  exact b.side sym a (h.flip sym) same i right

end Mettapedia.Combinatorics.WitnessRigidity.DistinctGraph
