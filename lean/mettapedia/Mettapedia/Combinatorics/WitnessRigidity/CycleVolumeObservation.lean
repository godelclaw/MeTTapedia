import Mettapedia.Combinatorics.WitnessRigidity.ListBranchClassification

/-!
# Families of ternary words isolated by local tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {s t : Finset V} {u v w : V} {p q l : List V}
variable {O : Colour → Colour → Prop} {a b : Colour} {E : V → V → Prop}

def Accept (O : Colour → Colour → Prop) (s : Finset V) (x y : V → Colour) :=
  ∀ i ∈ s, O (x i) (y i)

structure Family (O : Colour → Colour → Prop) (s : Finset V) where
  I : Type
  fi : Fintype I
  word : I → V → Colour
  test : I → V → Colour
  diag : ∀ i j, Accept O s (test i) (word j) ↔ i = j

attribute [instance] Family.fi

def Family.size (f : Family O s) := Fintype.card f.I

def Local (O : Colour → Colour → Prop) :=
  ∀ a, ∃ t : Bool → Colour, ∀ i j, O (t i) (shade a j) ↔ i = j

def Exclusion (a b : Colour) := b ≠ a

theorem exclusion : Local Exclusion := fun a => ⟨fun i => shade a (!i),twin a⟩

theorem equality : Local Eq :=
  fun a => ⟨shade a,fun _ _ => (shade_inj a).eq_iff⟩

theorem update {x y : V → Colour} (fresh : u ∉ s) :
    Accept O (insert u s) (Function.update x u a) (Function.update y u b) ↔
      O a b ∧ Accept O s x y := by
  have ne (i) (hi : i ∈ s) : i ≠ u := fun eq => fresh (eq ▸ hi)
  constructor
  · intro h
    refine ⟨by simpa using h _ (mem_insert_self _ _),?_⟩
    intro i hi
    simpa [Function.update_of_ne (ne i hi)] using h i (mem_insert_of_mem hi)
  rintro ⟨ok,h⟩ i hi
  rcases mem_insert.mp hi with rfl | m
  · simpa
  rw [Function.update_of_ne (ne i m),Function.update_of_ne (ne i m)]
  exact h i m

def base (O : Colour → Colour → Prop) (V : Type*) (P : Prop) [Decidable P] :
    Family O (∅ : Finset V) where
  I := Fin (if P then 1 else 0)
  fi := inferInstance
  word := fun _ _ => 0
  test := fun _ _ => 0
  diag := by
    intro i j
    have := i.isLt
    have := j.isLt
    simp [Accept]
    split_ifs at * <;> omega

end Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
