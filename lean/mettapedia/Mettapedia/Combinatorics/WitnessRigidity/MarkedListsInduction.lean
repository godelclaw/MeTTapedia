import Mettapedia.Combinatorics.WitnessRigidity.MarkedListsLeaf

/-!
# Prune to an unmarked remainder
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedLists
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {A s t : Finset V} {u v w : V}
variable {f g : V → Colour × Bool} {x y z : V → Colour}

def Safe (E : V → V → Prop) (A : Finset V) :=
  ∀ s : Finset V, (∀ i ∈ s, ¬Step E A s i) → ∀ i ∈ s, i ∉ A

def Rooted (E : V → V → Prop) (A : Finset V) :=
  ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, Step E A s i

theorem rooted_iff : Rooted E A ↔ Safe E A ∧ Forest E := by
  constructor
  · intro h
    constructor
    · intro s core v hv _
      obtain ⟨i,hi,step⟩ := h s ⟨v,hv⟩
      exact core i hi step
    intro s ne
    obtain ⟨i,hi,step⟩ := h s ne
    exact ⟨i,hi,step.1⟩
  rintro ⟨safe,tree⟩ s ne
  obtain ⟨i,hi,leaf⟩ := tree s ne
  by_contra! no
  exact no i hi ⟨leaf,fun mark => (safe s no i hi mark).elim⟩

theorem Safe.induct (h : Safe E A) (P : Finset V → Prop)
    (base : ∀ s, (∀ i ∈ s, i ∉ A) → P s)
    (add : ∀ s v, v ∉ s → Step E A s v → P s → P (insert v s)) (s : Finset V) : P s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ok : ∃ v ∈ s, Step E A s v
    · obtain ⟨v,hv,step⟩ := ok
      simpa only [insert_erase hv] using add (s.erase v) v (notMem_erase _ _)
        (step.mono (erase_subset _ _)) (ih _ (erase_ssubset hv))
    push Not at ok
    exact base s (h s ok)

variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
include sym irr

theorem Positive.add (h : Positive E A s) (fresh : v ∉ s) (step : Step E A s v) :
    Positive E A (insert v s) := by
  intro f hf
  obtain ⟨y,hy⟩ := h f hf
  obtain ⟨c,hc,yes⟩ := step.one hf y
  exact ⟨_,hy.put sym irr fresh hc yes⟩

theorem Step.drop (step : Step E A s v) (fresh : v ∉ s)
    (hf : Valid A f) (le : ∀ y, Accept E (insert v s) f y → Accept E (insert v s) g y)
    (h : Accept E s f y) : Accept E s g y := by
  obtain ⟨c,hc,yes⟩ := step.one hf y
  have above := le _ (h.put sym irr fresh hc yes)
  apply (above.mono (subset_insert _ _)).change
  intro i hi
  exact (Function.update_of_ne (by rintro rfl; contradiction : i ≠ v) _ _).symm

theorem Recover.add (h : Recover E A s) (fresh : v ∉ s) (step : Step E A s v) :
    Recover E A (insert v s) := by
  refine ⟨h.live.add sym irr fresh step,?_⟩
  intro f hf g hg same
  have law (y) : Accept E s f y ↔ Accept E s g y :=
    ⟨step.drop sym irr fresh hf (fun z => (same z).mp),
     step.drop sym irr fresh hg (fun z => (same z).mpr)⟩
  intro i hi
  rcases mem_insert.mp hi with rfl | m
  · obtain ⟨y,hy⟩ := h.live f hf
    apply step.identify (y := y) hf hg
    intro c hc
    constructor
    · intro yes
      have up := (same _).mp (hy.put sym irr fresh hc yes)
      simpa using up.2 _ (mem_insert_self _ _)
    intro yes
    have up := (same _).mpr (((law y).mp hy).put sym irr fresh hc yes)
    simpa using up.2 _ (mem_insert_self _ _)
  exact h.distinguish _ hf _ hg law i m

theorem Safe.recover [Fintype V] (h : Safe E A) (full : Exact E univ) (s : Finset V) :
    Recover E A s :=
  h.induct (Recover E A) (fun _ avoid => recover_plain (full.mono (subset_univ _)) avoid)
    (fun _ _ fresh step prev => prev.add sym irr fresh step) s

end Mettapedia.Combinatorics.WitnessRigidity.MarkedLists
