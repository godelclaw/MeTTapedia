import Mettapedia.Combinatorics.WitnessRigidity.SensorGrade
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Restricting the groups used to represent an observer

A dictionary lists the finite groups for which a value can be stored.
All larger groups take the maximum available value on their subsets.
The empty set and singletons have their prescribed value zero for free.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Dissimilarity
open Finset
variable {I : Type*} (H : Finset I → Prop)

noncomputable def parts (s : Finset I) : Finset (Finset I) := by
  classical
  exact s.powerset.filter fun t => t.card ≤ 1 ∨ H t

@[simp] theorem mem_parts {s t : Finset I} :
    t ∈ parts H s ↔ t ⊆ s ∧ (t.card ≤ 1 ∨ H t) := by
  classical
  simp [parts]

theorem parts_ne (s : Finset I) : (parts H s).Nonempty :=
  ⟨∅,by simp⟩

def Supported (g : Dissimilarity I) (K : Finset I → Prop) :=
  ∀ s, ∃ t ∈ parts K s, g.birth s = g.birth t

noncomputable def restrict (g : Dissimilarity I) (K : Finset I → Prop) :
    Dissimilarity I where
  birth s := (parts K s).sup' (parts_ne K s) g.birth
  nonneg s := by
    obtain ⟨t,ht⟩ := parts_ne K s
    exact (g.nonneg t).trans (le_sup' g.birth ht)
  bounded s := sup'_le _ _ (fun t _ => g.bounded t)
  mono := by
    intro s t st
    apply sup'_le
    intro u hu
    obtain ⟨sub,ok⟩ := (mem_parts K).mp hu
    exact le_sup' g.birth ((mem_parts K).mpr ⟨sub.trans st,ok⟩)
  small s small := by
    apply le_antisymm
    · apply sup'_le
      intro t ht
      exact (g.small _ ((card_le_card ((mem_parts K).mp ht).1).trans small)).le
    · obtain ⟨t,ht⟩ := parts_ne K s
      exact (g.nonneg t).trans (le_sup' g.birth ht)

variable {H} {g f : Dissimilarity I} {s t : Finset I}

theorem restrict_le (g : Dissimilarity I) (H : Finset I → Prop) (s : Finset I) :
    (g.restrict H).birth s ≤ g.birth s :=
  sup'_le (parts_ne H s) g.birth fun _ ht => g.mono ((mem_parts H).mp ht).1

theorem included (g : Dissimilarity I) (ht : t ∈ parts H s) :
    g.birth t ≤ (g.restrict H).birth s := le_sup' g.birth ht

theorem kept (g : Dissimilarity I) (hs : s.card ≤ 1 ∨ H s) :
    (g.restrict H).birth s = g.birth s :=
  le_antisymm (restrict_le ..) (g.included ((mem_parts H).mpr ⟨Subset.rfl,hs⟩))

theorem supported_restrict (g : Dissimilarity I) (H : Finset I → Prop) :
    (g.restrict H).Supported H := by
  intro s
  obtain ⟨t,ht,e⟩ := exists_mem_eq_sup' (parts_ne H s) g.birth
  exact ⟨t,ht,e.trans (g.kept ((mem_parts H).mp ht).2).symm⟩

theorem supported_iff : g.Supported H ↔ ∀ s, (g.restrict H).birth s = g.birth s := by
  constructor
  · intro h s
    obtain ⟨t,ht,e⟩ := h s
    exact le_antisymm (restrict_le ..) (e.le.trans (g.included ht))
  · intro h s
    obtain ⟨t,ht,e⟩ := supported_restrict g H s
    rw [h,h] at e
    exact ⟨t,ht,e⟩

/-- Among observers using the dictionary, restriction gives the greatest
one below the original. The statement also works at a finite cutoff. -/
theorem Supported.greatest {b : ℕ} (h : f.Supported H)
    (le : ∀ s : Finset I, s.card ≤ b → f.birth s ≤ g.birth s)
    (size : s.card ≤ b) : f.birth s ≤ (g.restrict H).birth s := by
  obtain ⟨t,ht,e⟩ := h s
  rw [e]
  exact (le t ((card_le_card ((mem_parts H).mp ht).1).trans size)).trans (g.included ht)

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Dissimilarity
