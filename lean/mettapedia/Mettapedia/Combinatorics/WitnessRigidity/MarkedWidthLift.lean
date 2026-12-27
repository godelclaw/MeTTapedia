import Mettapedia.Combinatorics.WitnessRigidity.MarkedTableNecessity

/-!
# Extension of identity minors by a local choice
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedWidth
open Finset DynamicCover Profile ForestCut MarkedLists MarkedTable Priced
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s : Finset V} {v : V}

structure Minor (E : V → V → Prop) (A s : Finset V) where
  I : Type
  fi : Fintype I
  word : I → V → Colour
  lists : I → V → Colour × Bool
  valid : ∀ i, Valid A (lists i)
  proper : ∀ j, Legal E s (word j)
  diag : ∀ i j, (∀ v ∈ s, admits (lists i v) (word j v)) ↔ i = j

attribute [instance] Minor.fi

def Minor.size (m : Minor E A s) := Fintype.card m.I

theorem update {a : Colour × Bool} {b : Colour} {f : V → Colour × Bool} {y : V → Colour}
    (fresh : v ∉ s) :
    (∀ i ∈ insert v s, admits (Function.update f v a i) (Function.update y v b i)) ↔
      (∀ i ∈ s, admits (f i) (y i)) ∧ admits a b := by
  have ne (i) (hi : i ∈ s) : i ≠ v := fun eq => fresh (eq ▸ hi)
  constructor
  · intro h
    refine ⟨?_,by simpa using h _ (mem_insert_self _ _)⟩
    intro i hi
    simpa [Function.update_of_ne (ne i hi)] using h i (mem_insert_of_mem hi)
  rintro ⟨h,ok⟩ i hi
  rcases mem_insert.mp hi with rfl | m
  · simpa
  rw [Function.update_of_ne (ne i m),Function.update_of_ne (ne i m)]
  exact h i m

theorem Minor.extend (m : Minor E A s) (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
    (fresh : v ∉ s) {B : Type} [Fintype B] (q : m.I → B → Colour × Bool)
    (w : m.I → B → Colour) (good : ∀ i a, (q i a).2 = true → v ∈ A)
    (free : ∀ i a, Available E s v (m.word i) (w i a))
    (matchAt : ∀ i a b, admits (q i a) (w i b) ↔ a = b) :
    ∃ n : Minor E A (insert v s), n.size = m.size * Fintype.card B := by
  let n : Minor E A (insert v s) := {
    I := m.I × B
    fi := inferInstance
    word := fun z => Function.update (m.word z.1) v (w z.1 z.2)
    lists := fun z => Function.update (m.lists z.1) v (q z.1 z.2)
    valid := by
      rintro ⟨i,a⟩ u
      by_cases e : u = v
      · subst u
        rw [Function.update_self]
        exact good i a
      rw [Function.update_of_ne e]
      exact m.valid i u
    proper := by
      rintro ⟨i,a⟩
      have h : Accept E s (Function.update (m.lists i) v (q i a)) (m.word i) := by
        refine ⟨m.proper i,?_⟩
        intro u hu
        rw [Function.update_of_ne (by rintro rfl; contradiction : u ≠ v)]
        exact (m.diag i i).mpr rfl u hu
      exact (h.put sym irr fresh (free i a) (by
        rw [Function.update_self]
        exact (matchAt i a a).mpr rfl)).1
    diag := by
      rintro ⟨i,a⟩ ⟨j,b⟩
      simp only [update fresh,m.diag,Prod.mk.injEq]
      by_cases e : i = j
      · subst j
        rw [matchAt]
      simp [e] }
  exact ⟨n,Fintype.card_prod _ _⟩

end Mettapedia.Combinatorics.WitnessRigidity.MarkedWidth
