import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic

/-!
# The spoke projection used in the Micromath comparison

The labelled clauses place five distinct spokes in six cyclic slots.
Keep only the occupied slots. Injectivity and the two different neighbours
of each label force the next slot to be occupied. The marked clauses
discard the remaining constraints on the order of the labels.
-/
namespace FourColor.SpokeProjection
open Fin.NatCast Fin.CommRing

def Labelled (atSlot : Fin 5 → Fin 6 → Prop) : Prop :=
  (∀ i, ∃ j, atSlot i j) ∧
  (∀ i j k, atSlot i j → atSlot i k → j = k) ∧
  (∀ i j k, atSlot i k → atSlot j k → i = j) ∧
  ∀ i j, atSlot i j → atSlot (i+1) (j+1) ∨ atSlot (i+1) (j-1)

def Marked (occupied : Fin 6 → Prop) : Prop :=
  (∃ i, occupied i) ∧ (∃ i, ¬ occupied i) ∧ ∀ i, occupied i → occupied (i+1)

theorem project {atSlot : Fin 5 → Fin 6 → Prop} (data : Labelled atSlot) :
    Marked (fun j => ∃ i, atSlot i j) := by
  obtain ⟨total,unique,distinct,edges⟩ := data
  choose f place using total
  refine ⟨⟨f 0,0,place 0⟩,?_,?_⟩
  · by_contra! full
    have onto : Function.Surjective f := by
      intro j
      obtain ⟨i,hit⟩ := full j
      exact ⟨i,unique i _ _ (place i) hit⟩
    have bad := Fintype.card_le_of_surjective f onto
    simp at bad
  · rintro j ⟨i,hit⟩
    have prev := edges (i-1) (f (i-1)) (place (i-1))
    rw [sub_add_cancel] at prev
    have step := edges i j hit
    rcases step with right | left
    · exact ⟨i+1,right⟩
    rcases prev with p | p
    · have eq : f (i-1) = j-1 := eq_sub_iff_add_eq.mpr (unique i _ _ p hit)
      rw [← eq] at left
      exact absurd (distinct _ _ _ (place _) left)
        ((by decide : ∀ k : Fin 5, k-1 ≠ k+1) i)
    · have eq : f (i-1) = j+1 := sub_eq_iff_eq_add.mp (unique i _ _ p hit)
      exact ⟨i-1,eq ▸ place (i-1)⟩

theorem no_gap (occupied : Fin 6 → Prop) : ¬ Marked occupied := by
  rintro ⟨⟨i,start⟩,⟨j,gap⟩,step⟩
  have reached (n : ℕ) : occupied (i + (n : Fin 6)) := by
    induction n with
    | zero => simpa using start
    | succ k ih => simpa [add_assoc] using step _ ih
  apply gap
  simpa using reached (j-i).val

theorem impossible (atSlot : Fin 5 → Fin 6 → Prop) : ¬ Labelled atSlot :=
  fun data => no_gap _ (project data)

end FourColor.SpokeProjection
