import MettapediaFourColor.EulerianFourStarGeometry

/-!
# Cancelling two degree-parity defects in an actual fold

The identified vertex fibre contains the hub and the selected opposite
pair. Their combined degree is even when the pair has equal parity.
Every other fibre is a singleton. Since the erased multiplicities are
even, the actual smaller rotation is Eulerian whenever these are the
only possible odd-degree vertices.
-/

namespace FourColor.FourFoldParityDefects

open Mettapedia.GraphTheory.FourColor
open EulerianSphere EulerianFourStar
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D)

theorem whole_fibre_count (v : V) :
    (Finset.univ.filter fun x : R.D => label R d (R.vertOf x) = v).card =
      ∑ u ∈ Finset.univ.filter (fun u : V => label R d u = v), degree R u := by
  let vertices := Finset.univ.filter fun u : V => label R d u = v
  let darts := Finset.univ.filter fun x : R.D => label R d (R.vertOf x) = v
  have partition : darts.card = ∑ u ∈ vertices, (darts.filter fun x => R.vertOf x = u).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩)
  rw [partition]
  apply Finset.sum_congr rfl
  intro u hu
  have same : darts.filter (fun x => R.vertOf x = u) = R.dartsAt u := by
    have label_u := (Finset.mem_filter.mp hu).2
    ext x
    simp only [darts,RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => h.2,fun h => ⟨h ▸ label_u,h⟩⟩
  exact congrArg Finset.card same

theorem fibre_even (legal : LegalPair R d)
    (paired : Even (degree R (neighbour R d 0) + degree R (neighbour R d 2)))
    (away : ∀ v, v ≠ neighbour R d 0 → v ≠ neighbour R d 2 → Even (degree R v))
    (v : V) :
    Even ((Finset.univ.filter fun x : R.D => label R d (R.vertOf x) = v).card) := by
  rw [whole_fibre_count]
  by_cases merged : v = neighbour R d 0
  · subst v
    have fibre : Finset.univ.filter (fun u : V => label R d u = neighbour R d 0) =
        {R.vertOf d,neighbour R d 0,neighbour R d 2} := by
      ext u
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,label_eq_first_iff,
        Identified,Finset.mem_insert,Finset.mem_singleton]
    rw [fibre]
    have hubEven := away (R.vertOf d) (neighbour_away R d 0).symm (neighbour_away R d 2).symm
    simpa [Finset.sum_insert,neighbour_away R d 0,neighbour_away R d 2,
      (neighbour_away R d 0).symm,(neighbour_away R d 2).symm,legal.distinct] using hubEven.add paired
  · have fibre : Finset.univ.filter (fun u : V => label R d u = v) =
        if Identified R d v then ∅ else {v} := by
      ext u
      by_cases identified : Identified R d v
      · simp only [if_pos identified,Finset.notMem_empty,iff_false,
          Finset.mem_filter,Finset.mem_univ,true_and]
        intro same
        by_cases iu : Identified R d u
        · exact merged (same.symm.trans ((label_eq_first_iff R d u).mpr iu))
        · have eq : u = v := by simpa [label,iu] using same
          exact iu (eq ▸ identified)
      · simp only [if_neg identified,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        constructor
        · intro same
          by_cases iu : Identified R d u
          · exact False.elim (merged (same.symm.trans ((label_eq_first_iff R d u).mpr iu)))
          · simpa [label,iu] using same
        · rintro rfl
          simp [label,identified]
    rw [fibre]
    by_cases identified : Identified R d v
    · simp [identified]
    · simp only [if_neg identified,Finset.sum_singleton]
      exact away v (fun h => identified (Or.inr (Or.inl h)))
        (fun h => identified (Or.inr (Or.inr h)))

theorem even_reduced (geometry : Geometry R) (four : degree R (R.vertOf d) = 4)
    (minimum : ∀ v, 4 ≤ degree R v) (legal : LegalPair R d)
    (paired : Even (degree R (neighbour R d 0) + degree R (neighbour R d 2)))
    (away : ∀ v, v ≠ neighbour R d 0 → v ≠ neighbour R d 2 → Even (degree R v)) :
    EvenDegrees (reduced R d geometry four minimum legal) := by
  intro v
  have balance := folded_degree_balance R d geometry four minimum legal v
  have total := fibre_even R d legal paired away v.val
  rw [← balance,Nat.even_add] at total
  exact total.mpr (erased_degree_even R d geometry four minimum v.val)

end
end FourColor.FourFoldParityDefects
