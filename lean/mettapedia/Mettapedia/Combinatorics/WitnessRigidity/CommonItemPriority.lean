import Mettapedia.Combinatorics.WitnessRigidity.CommonItemFooling

/-!
# Disjoint certificates by the first player missing an item
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonItem
open Finset
open scoped Classical

variable {I U : Type*} [Fintype I] [LinearOrder I] [Fintype U]

/-- A local test that player j is the first player missing the item. -/
def check (j i : I) (v : Bool) := (i = j → v = false) ∧ (i < j → v = true)

theorem first (v : I → Bool) : (¬ ∀ i, v i = true) ↔ ∃ j, ∀ i, check j i (v i) := by
  constructor
  · intro no
    let s := univ.filter fun i => v i ≠ true
    have ns : s.Nonempty := by
      push Not at no
      exact ⟨no.choose,mem_filter.mpr ⟨mem_univ _,no.choose_spec⟩⟩
    refine ⟨s.min' ns,fun i => ⟨?_,?_⟩⟩
    · rintro rfl
      simpa using (mem_filter.mp (min'_mem _ ns)).2
    intro lt
    by_contra e
    exact (not_le_of_gt lt) (min'_le s i (mem_filter.mpr ⟨mem_univ _,e⟩))
  rintro ⟨j,h⟩ all
  have e := (h j).1 rfl
  simp [all] at e

omit [Fintype I] in
theorem only {v : I → Bool} {j k : I}
    (a : ∀ i, check j i (v i)) (b : ∀ i, check k i (v i)) : j = k := by
  rcases lt_trichotomy j k with lt|eq|gt
  · have e := (a j).1 rfl
    simp [(b j).2 lt] at e
  · exact eq
  have e := (b k).1 rfl
  simp [(a k).2 gt] at e

theorem miss_upper : Tiles miss (univ : Finset I) (univ : Finset (U → I))
    (fun f i x => ∀ b, check (f b) i (x b)) := by
  constructor
  · constructor
    intro x _
    constructor
    · intro no
      choose f hf using fun b : U => (first (fun i => x i b)).mp (fun h => no ⟨b,h⟩)
      exact ⟨f,mem_univ _,fun i b => hf b i⟩
    rintro ⟨f,_,h⟩ ⟨b,q⟩
    exact (first (fun i => x i b)).mpr ⟨f b,fun i => h i b⟩ q
  intro x _ f _ g _ a b
  exact funext fun u => only (v := fun i => x i u) (fun i => a i u) (fun i => b i u)

end Mettapedia.Combinatorics.WitnessRigidity.CommonItem
