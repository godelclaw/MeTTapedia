import Mettapedia.Combinatorics.WitnessRigidity.CycleVolumeSupply

/-!
# Multiplying independently isolated families over components
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {s t : Finset V} {u v w : V} {p q l : List V}
variable {O : Colour → Colour → Prop} {a b : Colour} {E : V → V → Prop}
variable {B : ℕ}

noncomputable def mix (s : Finset V) (x y : V → Colour) (i : V) :=
  if i ∈ s then x i else y i

theorem mix_left (x y : V → Colour) (hi : u ∈ s) : mix s x y u = x u := ite_eq_left hi

theorem mix_right (x y : V → Colour) (d : Disjoint s t) (hi : u ∈ t) :
    mix s x y u = y u := ite_eq_right (disjoint_right.mp d hi)

theorem split (x y z w : V → Colour) (d : Disjoint s t) :
    Accept O (s ∪ t) (mix s x y) (mix s z w) ↔ Accept O s x z ∧ Accept O t y w := by
  constructor
  · intro test
    constructor
    · intro i hi
      simpa only [mix_left _ _ hi] using test i (mem_union_left t hi)
    intro i hi
    simpa only [mix_right _ _ d hi] using test i (mem_union_right s hi)
  rintro ⟨left,right⟩ i hi
  rcases mem_union.mp hi with a | b
  · rw [mix_left _ _ a,mix_left _ _ a]
    exact left i a
  rw [mix_right _ _ d b,mix_right _ _ d b]
  exact right i b

theorem legal_mix (sym : Std.Symm E) (apart : Apart E s t) {x y : V → Colour}
    (left : Legal E s x) (right : Legal E t y) : Legal E (s ∪ t) (mix s x y) := by
  intro i hi j hj e
  rcases mem_union.mp hi with a | b <;> rcases mem_union.mp hj with c | d
  · rw [mix_left _ _ a,mix_left _ _ c]
    exact left _ a _ c e
  · exact False.elim (apart.2 _ a _ d e)
  · exact False.elim (apart.2 _ c _ b (sym.symm _ _ e))
  rw [mix_right _ _ apart.1 b,mix_right _ _ apart.1 d]
  exact right _ b _ d e

theorem Supply.union (h : Supply O B E s) (k : Supply O B E t)
    (sym : Std.Symm E) (apart : Apart E s t) : Supply O B E (s ∪ t) := by
  obtain ⟨f,sf,lf⟩ := h
  obtain ⟨g,sg,lg⟩ := k
  let m : Family O (s ∪ t) := {
    I := f.I × g.I
    fi := inferInstance
    word := fun i => mix s (f.word i.1) (g.word i.2)
    test := fun i => mix s (f.test i.1) (g.test i.2)
    diag := by
      rintro ⟨i,a⟩ ⟨j,b⟩
      simp only [split _ _ _ _ apart.1,f.diag,g.diag,Prod.mk.injEq] }
  refine ⟨m,?_,fun i => legal_mix sym apart (lf i.1) (lg i.2)⟩
  have eq : m.size = f.size * g.size := by simp [Family.size,m]
  rw [eq,mul_pow,card_union_of_disjoint apart.1,pow_add]
  exact Nat.mul_le_mul sf sg

end Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
