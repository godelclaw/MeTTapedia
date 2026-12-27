import Mettapedia.Combinatorics.WitnessRigidity.CycleVolumeObservation

/-!
# A new site selects one of several different continuation families
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {s t : Finset V} {u v w : V} {p q l : List V}
variable {O : Colour → Colour → Prop} {a b : Colour} {E : V → V → Prop}

variable {A : Type} [Fintype A] {letter mark : A → Colour}
variable (fresh : u ∉ s) (pick : ∀ i j, O (mark i) (letter j) ↔ i = j)
  (next : A → Family O s)

noncomputable def branch : Family O (insert u s) where
  I := Σ i, (next i).I
  fi := inferInstance
  word := fun z => Function.update ((next z.1).word z.2) u (letter z.1)
  test := fun z => Function.update ((next z.1).test z.2) u (mark z.1)
  diag := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    rw [update fresh,pick]
    by_cases e : i = j
    · subst j
      simp [Family.diag]
    exact iff_of_false (fun h => e h.1) (fun h => e (congrArg Sigma.fst h))

theorem branch_size :
    (branch fresh pick next).size = ∑ i, (next i).size := by
  change Fintype.card (Σ i, (next i).I) = _
  rw [Fintype.card_sigma]
  rfl

theorem branch_word (l : List V) (incl : l.toFinset ⊆ s)
    (z : (branch fresh pick next).I) :
    ∃ i j, (branch fresh pick next).word z u = letter i ∧
      l.map ((branch fresh pick next).word z) = l.map ((next i).word j) := by
  obtain ⟨i,j⟩ := z
  refine ⟨i,j,by simp [branch],?_⟩
  apply List.map_congr_left
  intro v hv
  have ne : v ≠ u := fun eq => fresh (eq ▸ incl (List.mem_toFinset.mpr hv))
  exact Function.update_of_ne ne _ _

end Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
