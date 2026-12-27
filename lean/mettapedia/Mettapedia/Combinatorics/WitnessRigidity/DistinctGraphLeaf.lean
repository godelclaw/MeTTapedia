import Mettapedia.Combinatorics.WitnessRigidity.DistinctGraphExact

/-!
# Adding a leaf preserves all row distinctions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DistinctGraph
open Finset DynamicCover Profile MenuForce ForestCut CycleLists
open scoped Classical

variable {V : Type*} {E F : V → V → Prop} {s t : Finset V}
variable {u v w : V} {x y z : V → Colour}

variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
include sym irr

theorem Test.put (h : Test E s x y) (fresh : v ∉ s) {c d : Colour}
    (choice : ∀ u ∈ s, E v u → y u = c) (nc : d ≠ c) (nx : d ≠ x v) :
    Test E (insert v s) x (Function.update y v d) := by
  obtain ⟨b,rfl⟩ := (shade_range _ _).mp nc
  refine ⟨Leaf.extend sym irr fresh choice h.1 b,?_⟩
  intro i hi
  rcases mem_insert.mp hi with rfl | m
  · rwa [Function.update_self]
  rw [Function.update_of_ne (by rintro rfl; contradiction : i ≠ v)]
  exact h.2 _ m

theorem Test.add (h : Test E s x y) (fresh : v ∉ s) (leaf : Leaf E s v) :
    ∃ z, Test E (insert v s) x z ∧ ∀ i ∈ s, z i = y i := by
  obtain ⟨c,choice⟩ := leaf.choose y
  obtain ⟨d,nc,nx⟩ := third c (x v)
  exact ⟨_,h.put sym irr fresh choice nc nx.symm,fun i hi =>
    Function.update_of_ne (by rintro rfl; contradiction) _ _⟩

theorem project (fresh : v ∉ s) (leaf : Leaf E s v)
    (le : ∀ y, Test E (insert v s) x y → Test E (insert v s) z y)
    (y) (hy : Test E s x y) : Test E s z y := by
  obtain ⟨w,ok,eq⟩ := hy.add sym irr fresh leaf
  exact ((le w ok).mono (subset_insert _ _)).change fun i hi => (eq i hi).symm

theorem Exact.leaf (h : Exact E s) (fresh : v ∉ s) (leaf : Leaf E s v) :
    Exact E (insert v s) := by
  constructor
  · intro x
    obtain ⟨y,hy⟩ := h.live x
    obtain ⟨z,hz,_⟩ := hy.add sym irr fresh leaf
    exact ⟨z,hz⟩
  intro x z same
  have eq (y) : Test E s x y ↔ Test E s z y :=
    ⟨project sym irr fresh leaf (fun w => (same w).mp) y,
     project sym irr fresh leaf (fun w => (same w).mpr) y⟩
  intro i hi
  rcases mem_insert.mp hi with rfl | m
  · obtain ⟨y,hy⟩ := h.live x
    obtain ⟨c,choice⟩ := leaf.choose y
    by_contra diff
    by_cases ne : z i = c
    · have hit := ((eq y).mp hy).put sym irr fresh choice
        (show x i ≠ c by rwa [← ne]) diff
      exact ((same _).mpr hit).2 i (mem_insert_self _ _) (Function.update_self _ _ _)
    have hit := hy.put sym irr fresh choice ne (Ne.symm diff)
    exact ((same _).mp hit).2 i (mem_insert_self _ _) (Function.update_self _ _ _)
  exact h.separate x z eq i m

end Mettapedia.Combinatorics.WitnessRigidity.DistinctGraph
