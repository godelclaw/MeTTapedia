import Mettapedia.Combinatorics.WitnessRigidity.BinaryGridLeaves

/-!
# Building a square identity minor one leaf at a time
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ForestCut
open Finset DynamicCover Profile Priced SpokeFit MenuForce BinaryGrid
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {s t : Finset V} {v : V}

def Leaf (E : V → V → Prop) (s : Finset V) (v : V) :=
  ∀ u ∈ s, E v u → ∀ w ∈ s, E v w → u = w

/-- Every nonempty induced subgraph has a vertex of degree at most one. -/
def Forest (E : V → V → Prop) :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, Leaf E s v

def Legal (E : V → V → Prop) (s : Finset V) (y : V → Colour) :=
  ∀ i ∈ s, ∀ j ∈ s, E i j → y i ≠ y j

structure Pack (E : V → V → Prop) (s : Finset V) where
  I : Type
  fi : Fintype I
  size : Fintype.card I = 2^s.card
  word : I → V → Colour
  test : I → V → Colour
  legal : ∀ i, Legal E s (word i)
  diag : ∀ i j, Avoid (word j) (test i) s ↔ i = j

attribute [instance] Pack.fi

def empty (E : V → V → Prop) : Pack E ∅ where
  I := Unit
  fi := inferInstance
  size := by simp
  word _ _ := 0
  test _ _ := 1
  legal _ := by simp [Legal]
  diag _ _ := by simp [Avoid]

theorem Leaf.choose (h : Leaf E s v) (y : V → Colour) :
    ∃ c, ∀ u ∈ s, E v u → y u = c := by
  by_cases e : ∃ u ∈ s, E v u
  · obtain ⟨u,hu,eu⟩ := e
    exact ⟨y u,fun w hw ew => congrArg y (h w hw ew u hu eu)⟩
  exact ⟨0,fun u hu eu => False.elim (e ⟨u,hu,eu⟩)⟩

theorem Leaf.extend (sym : Std.Symm E) (irr : ∀ i, ¬E i i) (fresh : v ∉ s)
    {c : Colour} {y : V → Colour} (choice : ∀ u ∈ s, E v u → y u = c)
    (legal : Legal E s y) (b : Bool) :
    Legal E (insert v s) (Function.update y v (shade c b)) := by
  intro i hi j hj e
  have ne : shade c b ≠ c := (shade_range _ _).mpr ⟨b,rfl⟩
  have out (u) (hu : u ∈ s) : u ≠ v := fun eq => fresh (eq ▸ hu)
  rcases mem_insert.mp hi with rfl | h1 <;> rcases mem_insert.mp hj with rfl | h2
  · exact False.elim (irr _ e)
  · rwa [Function.update_self,Function.update_of_ne (out j h2),choice j h2 e]
  · rw [Function.update_self,Function.update_of_ne (out i h1),choice i h1 (sym.symm _ _ e)]
    exact ne.symm
  rw [Function.update_of_ne (out i h1),Function.update_of_ne (out j h2)]
  exact legal i h1 j h2 e

end Mettapedia.Combinatorics.WitnessRigidity.ForestCut
