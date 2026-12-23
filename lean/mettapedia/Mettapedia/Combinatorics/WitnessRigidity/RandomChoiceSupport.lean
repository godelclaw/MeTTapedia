import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceRemaining

/-!
# Counterrules and covers have exactly the same attainable support bounds
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
open Finset
open scoped Classical
open HierarchicalChoice
variable {A B W : Type*}


def support [DecidableEq A] [Fintype B] [Fintype W] (g : B × W → A × Bool) :=
  univ.image fun y => (g y).1

variable [DecidableEq A] [Fintype B] [Fintype W] {T : Table A B W} {s : Finset A}

theorem obstruction (h : ¬ SomeGroup s T) :
    ∃ g, Counter (two 1) (two 2) (accept T) g ∧ support g ⊆ s := by
  unfold SomeGroup Survives Good at h
  push Not at h
  choose i hi b hb using h
  let g (y : B × W) := (i y.1,b y.1 y.2)
  refine ⟨g,⟨fun y => hb y.1 y.2,?_⟩,?_⟩
  · intro y v
    right
    by_cases he : y.1 = v.1
    · simp [two,g,he]
    simp only [two,g,he,↓reduceIte]
    split <;> decide
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact hi y.1

theorem certificate [Nonempty W] :
    (∃ g, Counter (two 1) (two 2) (accept T) g ∧ support g ⊆ s) ↔ ¬ SomeGroup s T := by
  refine ⟨?_,obstruction⟩
  rintro ⟨g,⟨hg,hc⟩,hs⟩ ⟨j,hj⟩
  obtain ⟨w⟩ := ‹Nonempty W›
  let i := (g (j,w)).1
  have hi : i ∈ s := hs (mem_image_of_mem _ (mem_univ (j,w)))
  obtain ⟨v,hv⟩ := hj _ hi
  have he : (g (j,v)).1 = i := by
    rcases hc (j,v) (j,w) with he|he
    · exact congrArg Prod.fst he
    by_contra hn
    change (g (j,v)).1 ≠ (g (j,w)).1 at hn
    simp [two,hn] at he
  apply hg (j,v)
  simpa only [accept,he] using (show T j (g (j,v)).1 v (g (j,v)).2 = true by rw [he];exact hv _)

theorem upper_support {l : ℕ} (h : ¬ Common T) (hr : (remaining s T).card ≤ l) :
    ∃ g, Counter (two 1) (two 2) (accept T) g ∧ (support g).card ≤ s.card + l := by
  obtain ⟨t,ht,hn⟩ := trim (s := s) h
  obtain ⟨g,hg,hs⟩ := obstruction hn
  exact ⟨g,hg,(card_le_card hs).trans (ht.trans (Nat.add_le_add_left hr _))⟩

end Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
