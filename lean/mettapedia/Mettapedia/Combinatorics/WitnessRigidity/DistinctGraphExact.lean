import Mettapedia.Combinatorics.WitnessRigidity.CycleListsPropagate
import Mettapedia.Combinatorics.WitnessRigidity.ForestCutCircuit

/-!
# When every list assignment has a different nonempty row
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DistinctGraph
open Finset DynamicCover Profile MenuForce ForestCut CycleLists
open scoped Classical

variable {V : Type*} {E F : V → V → Prop} {s t : Finset V}
variable {u v w : V} {x y z : V → Colour}

def Test (E : V → V → Prop) (s : Finset V) (x y : V → Colour) :=
  Legal E s y ∧ Avoid y x s

structure Exact (E : V → V → Prop) (s : Finset V) : Prop where
  live : ∀ x, ∃ y, Test E s x y
  separate : ∀ x z, (∀ y, Test E s x y ↔ Test E s z y) → Same x z s

theorem Test.change (h : Test E s x y) (eq : ∀ i ∈ s, z i = y i) : Test E s x z := by
  constructor
  · intro i hi j hj e
    rw [eq i hi,eq j hj]
    exact h.1 i hi j hj e
  intro i hi
  rw [eq i hi]
  exact h.2 i hi

theorem Test.restrict (h : Test E s x y) (st : t ⊆ s)
    (sub : ∀ i ∈ t, ∀ j ∈ t, F i j → E i j) : Test F t x y :=
  ⟨fun i hi j hj e => h.1 _ (st hi) _ (st hj) (sub i hi j hj e),fun i hi => h.2 i (st hi)⟩

theorem Test.mono (h : Test E s x y) (st : t ⊆ s) : Test E t x y :=
  h.restrict st fun _ _ _ _ e => e

theorem Exact.restrict (h : Exact E s) (st : t ⊆ s)
    (sub : ∀ i ∈ t, ∀ j ∈ t, F i j → E i j) : Exact F t := by
  constructor
  · intro x
    obtain ⟨y,hy⟩ := h.live x
    exact ⟨y,hy.restrict st sub⟩
  intro x z same
  let f := fun (x : V → Colour) (i : V) => if i ∈ t then x i else 0
  have law (a b) (le : ∀ y, Test F t a y → Test F t b y) (y) (hy : Test E s (f a) y) :
      Test E s (f b) y := by
    have low := hy.restrict st sub
    have hit := le y ⟨low.1,fun i hi => by simpa [f,hi] using low.2 _ hi⟩
    refine ⟨hy.1,?_⟩
    intro i hi
    by_cases small : i ∈ t
    · simpa [f,small] using hit.2 i small
    simpa [f,small] using hy.2 i hi
  have eq := h.separate (f x) (f z) fun y =>
    ⟨law x z (fun _ => (same _).mp) y,law z x (fun _ => (same _).mpr) y⟩
  exact fun i hi => by simpa [f,hi] using eq i (st hi)

theorem Exact.mono (h : Exact E s) (st : t ⊆ s) : Exact E t :=
  h.restrict st fun _ _ _ _ e => e

theorem exact_empty (E : V → V → Prop) : Exact E ∅ :=
  ⟨fun x => ⟨x,by simp [Test,Legal,Avoid]⟩,fun _ _ _ => by simp [Same]⟩

end Mettapedia.Combinatorics.WitnessRigidity.DistinctGraph
