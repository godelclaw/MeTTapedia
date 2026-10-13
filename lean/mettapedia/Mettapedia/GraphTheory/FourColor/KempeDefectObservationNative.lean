import Mettapedia.GraphTheory.FourColor.KempeDefectObservation
import Mettapedia.GraphTheory.FourColor.KempeDefectCutLawNative

/-! # Exact defect observation on the literal six-port exterior

The retained vertex graph is built from the fifty-one actual internal edges
of `KempeDefectCutLawNative`. A checked spanning tree proves connectivity.
For every proper field on its fifty-seven edges, the complete internal
defect observation and one ordered root star determine that entire field.
No new colouring table, geometric supply or successful repair is assumed.
-/

namespace Mettapedia.GraphTheory.FourColor.KempeDefectObservationNative

open KempeDefectCutLaw KempeDefectCutLawNative KempeDefectObservation

def retainedGraph : SimpleGraph Vertex where
  Adj u v := u ≠ v ∧ ∃ e : Internal,
    ((ends e).1 = u ∧ (ends e).2 = v) ∨
    ((ends e).1 = v ∧ (ends e).2 = u)
  symm := ⟨by
    rintro u v ⟨different, e, first | second⟩
    · exact ⟨different.symm, e, Or.inr first⟩
    · exact ⟨different.symm, e, Or.inl second⟩⟩
  loopless := ⟨by intro v h; exact h.1 rfl⟩

instance : DecidableRel retainedGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ∃ e : Internal,
    ((ends e).1 = u ∧ (ends e).2 = v) ∨
    ((ends e).1 = v ∧ (ends e).2 = u)))

def parent : Vertex → Vertex :=
  ![0, 0, 24, 22, 8, 6, 12, 10, 7, 10, 11, 0, 11, 1, 15, 16, 13, 18,
    1, 20, 0, 20, 21, 19, 17, 4, 14, 28, 15, 35, 29, 30, 33, 34, 35, 13]

def depth : Vertex → Nat :=
  ![0, 1, 5, 4, 5, 4, 3, 3, 4, 3, 2, 1, 2, 2, 5, 4, 3, 3,
    2, 2, 1, 2, 3, 3, 4, 6, 6, 6, 5, 4, 5, 6, 6, 5, 4, 3]

theorem parent_law : ∀ v, v ≠ (0 : Vertex) →
    depth (parent v) < depth v ∧ retainedGraph.Adj (parent v) v := by
  decide +kernel

theorem reachable_root (v : Vertex) : retainedGraph.Reachable 0 v := by
  refine (measure depth).wf.induction v ?_
  intro w ih
  by_cases atRoot : w = 0
  · subst w
    exact .refl 0
  · exact (ih (parent w) (parent_law w atRoot).1).trans
      (parent_law w atRoot).2.reachable

theorem connected : retainedGraph.Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable retainedGraph).mpr ⟨0, reachable_root⟩

theorem internal_star_slots : ∀ e : Internal, ∃ i j,
    star (ends e).1 i = (⟨e.val, by omega⟩ : Edge) ∧
    star (ends e).2 j = (⟨e.val, by omega⟩ : Edge) := by
  decide +kernel

theorem star_covers : ∀ e : Edge, ∃ v i, star v i = e := by decide +kernel

theorem shared_star_edge {u v : Vertex} (adjacent : retainedGraph.Adj u v) :
    ∃ i j, star u i = star v j := by
  obtain ⟨_, e, forward | backward⟩ := adjacent
  · obtain ⟨i, j, hi, hj⟩ := internal_star_slots e
    exact ⟨i, j, by rw [← forward.1, ← forward.2, hi, hj]⟩
  · obtain ⟨i, j, hi, hj⟩ := internal_star_slots e
    exact ⟨j, i, by rw [← backward.2, ← backward.1, hi, hj]⟩

abbrev Field := (IncidenceKempeSwitch.graph inc Finset.univ).Coloring (Fin 3)

theorem star_proper (C : Field) (v : Vertex) : Function.Injective (C ∘ star v) := by
  intro i j equal
  by_contra different
  exact (star_distinct star star_data.1 star_data.2.1 star_data.2.2 C v different) equal

/-- Equality of observations reconstructs every internal and port edge colour. -/
theorem colouring_eq_of_root_and_defects (C D : Field)
    (sameRoot : ∀ i, C (star 0 i) = D (star 0 i))
    (sameDefects : ∀ e : Internal,
      nonsingular ends (orientation star C) e =
        nonsingular ends (orientation star D) e) : C = D := by
  have along : ∀ {u v}, retainedGraph.Adj u v →
      (spin (C ∘ star u) == spin (C ∘ star v)) =
        (spin (D ∘ star u) == spin (D ∘ star v)) := by
    rintro u v ⟨_, e, forward | backward⟩
    · simpa only [nonsingular, orientation, spin, Function.comp_apply,
        forward.1, forward.2] using sameDefects e
    · simpa only [nonsingular, orientation, spin, Function.comp_apply,
        backward.1, backward.2, Bool.beq_comm] using sameDefects e
  have whole := field_eq_of_connected retainedGraph star shared_star_edge C D
    (star_proper C) (star_proper D) along connected 0 (funext sameRoot) star_covers
  exact DFunLike.ext _ _ (congrFun whole)

def observation (C : Field) : (Fin 3 → Fin 3) × (Internal → Bool) :=
  (C ∘ star 0, nonsingular ends (orientation star C))

theorem observation_injective : Function.Injective observation := by
  intro C D same
  apply colouring_eq_of_root_and_defects C D
  · exact congrFun (congrArg Prod.fst same)
  · exact congrFun (congrArg Prod.snd same)

end Mettapedia.GraphTheory.FourColor.KempeDefectObservationNative
