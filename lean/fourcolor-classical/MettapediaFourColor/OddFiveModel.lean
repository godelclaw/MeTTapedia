import MettapediaFourColor.OddFivePorts

/-!
# Whole-graph recognition of every odd all-five fan

Actual source stars and the chordless rim identify the complete paired
fan, retaining the entire original exterior. The evaluation isomorphism
uses the same purely geometric indexing as the single-six operation.
No colouring or successful repair is part of this recognition.
-/
namespace FourColor.OddFiveModel

open SimpleGraph Equiv Equiv.Perm PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
open OddSingleSixPorts (Exterior keep)
open OddSingleSixRecognition (nativePetal)
open OddSingleSixModel (equiv hub_exterior petal_not_kept)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart)

local notation "R" => PuncturedStarReturns.rim rotation d (n := 2 * m)
local notation "I" => OddSingleSixIndices.slot (m := m)

private theorem positive (p : Petal (m + 2)) : 1 ≤ (I p).val := by
  rcases p with ⟨i,b⟩
  cases b <;> simp only [OddSingleSixIndices.slot,Fin.val_mk,
    Bool.false_eq_true,ite_false,ite_true] <;> omega

variable (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = 2 * m + 5)

variable (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 5),
    G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m) i) = 5)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (minimum : ∀ v, 5 ≤ G.degree v)

local notation "P" => OddFivePorts.port rotation d (m := m) cyclic arity tri five sphere minimum
local notation "B" => FiveRimAnnulus.boundary rotation d cyclic arity tri

omit [DecidableEq V] in
private theorem avoids (v : Exterior rotation d (m := m)) (p : Petal (m + 2)) :
    v.val ≠ nativePetal rotation d p := fun same =>
  petal_not_kept rotation d p (same ▸ v.property)

include five in
theorem petal_exterior (p : Petal (m + 2)) (v : Exterior rotation d (m := m)) :
    G.Adj (nativePetal rotation d p) v.val ↔
      v ∈ attachments (m := m + 2) (V := Exterior rotation d (m := m))
        ((P) (tip (m := m + 2))) ((P) (tip (m := m + 2)))
        ((P) ∘ hat (m := m + 2)) ((P) ∘ free (m := m + 2)) p := by
  have nonzero : I p ≠ 0 := by
    intro same
    have value := congrArg Fin.val same
    have low := positive p
    simp only [Fin.val_zero] at value
    omega
  constructor
  · intro edge
    rcases FiveRimAnnulus.neighbours rotation d cyclic arity tri five (I p) v.val edge with
      next | hub | previous | left | right
    · rcases p with ⟨i,b⟩
      cases b
      · have index : I (i,false) + 1 = I (i,true) := by
          apply Fin.ext
          simp only [Fin.val_add,Fin.val_one,OddSingleSixIndices.slot,Fin.val_mk,
            Bool.false_eq_true,ite_false,ite_true]
          rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
        exact (avoids rotation d v (i,true) (next.trans (congrArg R index))).elim
      · by_cases last : i.val + 1 = m + 2
        · have index : I (i,true) + 1 = 0 := by
            apply Fin.ext
            simp only [Fin.val_add,Fin.val_one,OddSingleSixIndices.slot,ite_true,Fin.val_zero]
            rw [show 2 * i.val + 1 + 1 + 1 = 2 * m + 5 by omega,Nat.mod_self]
          exact Or.inr (Or.inr ⟨last,Subtype.ext (next.trans (congrArg R index))⟩)
        · let j : Fin (m + 2) := ⟨i.val + 1,by have := i.isLt; omega⟩
          have index : I (i,true) + 1 = I (j,false) := by
            apply Fin.ext
            simp only [Fin.val_add,Fin.val_one,OddSingleSixIndices.slot,Fin.val_mk,
              Bool.false_eq_true,ite_false,ite_true,j]
            rw [Nat.mod_eq_of_lt (by have := j.isLt; dsimp [j] at this; omega)]
            omega
          exact (avoids rotation d v (j,false) (next.trans (congrArg R index))).elim
    · exact (v.property.1 hub).elim
    · rcases p with ⟨i,b⟩
      cases b
      · by_cases first : i.val = 0
        · have index : I (i,false) - 1 = 0 := by
            apply Fin.ext
            rw [Fin.val_sub_one_of_ne_zero nonzero]
            simp only [OddSingleSixIndices.slot,Fin.val_mk,
              Bool.false_eq_true,ite_false,Fin.val_zero]
            omega
          exact Or.inr (Or.inr ⟨first,Subtype.ext (previous.trans (congrArg R index))⟩)
        · let j : Fin (m + 2) := ⟨i.val - 1,by have := i.isLt; omega⟩
          have index : I (i,false) - 1 = I (j,true) := by
            apply Fin.ext
            rw [Fin.val_sub_one_of_ne_zero nonzero]
            simp only [OddSingleSixIndices.slot,Fin.val_mk,j,Bool.false_eq_true,ite_false,ite_true]
            omega
          exact (avoids rotation d v (j,true) (previous.trans (congrArg R index))).elim
      · have index : I (i,true) - 1 = I (i,false) := by
          apply Fin.ext
          rw [Fin.val_sub_one_of_ne_zero nonzero]
          simp only [OddSingleSixIndices.slot,Fin.val_mk,Bool.false_eq_true,ite_false,ite_true]
          omega
        exact (avoids rotation d v (i,false) (previous.trans (congrArg R index))).elim
    · rcases p with ⟨i,b⟩
      cases b
      · apply Or.inl
        apply Subtype.ext
        simp only [Function.comp_apply]
        rw [OddFivePorts.hat_value]
        simp only [Fin.val_castSucc]
        have index : I (i,false) - 1 = (⟨2 * i.val,by omega⟩ : Fin (2 * m + 5)) := by
          apply Fin.ext
          rw [Fin.val_sub_one_of_ne_zero nonzero]
          simp only [OddSingleSixIndices.slot,Fin.val_mk,Bool.false_eq_true,ite_false]
          omega
        exact left.trans (congrArg B index)
      · apply Or.inr ∘ Or.inl
        apply Subtype.ext
        simp only [Function.comp_apply]
        rw [OddFivePorts.free_value]
        have index : I (i,true) - 1 = (⟨2 * i.val + 1,by omega⟩ : Fin (2 * m + 5)) := by
          apply Fin.ext
          rw [Fin.val_sub_one_of_ne_zero nonzero]
          simp only [OddSingleSixIndices.slot,Fin.val_mk,ite_true]
          omega
        exact left.trans (congrArg B index)
    · rcases p with ⟨i,b⟩
      cases b
      · apply Or.inr ∘ Or.inl
        apply Subtype.ext
        simp only [Function.comp_apply]
        rw [OddFivePorts.free_value]
        exact right
      · apply Or.inl
        apply Subtype.ext
        simp only [Function.comp_apply]
        rw [OddFivePorts.hat_value]
        simp only [Fin.val_succ]
        exact right
  · rcases p with ⟨i,b⟩
    cases b
    · rintro (rfl | rfl | ⟨first,rfl⟩)
      · simp only [Function.comp_apply]
        rw [OddFivePorts.hat_value]
        simp only [Fin.val_castSucc]
        have index : I (i,false) - 1 = (⟨2 * i.val,by omega⟩ : Fin (2 * m + 5)) := by
          apply Fin.ext
          rw [Fin.val_sub_one_of_ne_zero nonzero]
          simp only [OddSingleSixIndices.slot,Fin.val_mk,Bool.false_eq_true,ite_false]
          omega
        rw [← index]
        exact (FiveRimAnnulus.inner_corner rotation d cyclic arity tri five _).1
      · simp only [Function.comp_apply]
        rw [OddFivePorts.free_value]
        exact (FiveRimAnnulus.last_corner rotation d cyclic arity tri five _).1
      · have index : I (i,false) = 1 := by
          apply Fin.ext
          simp only [OddSingleSixIndices.slot,Fin.val_mk,Bool.false_eq_true,ite_false,Fin.val_one]
          omega
        change G.Adj (R (I (i,false))) (R 0)
        rw [index]
        exact (Corner.rotate rotation tri
          (EvenWheelBoundaryReading.hub_corner rotation d cyclic arity 0)).1.symm
    · rintro (rfl | rfl | ⟨last,rfl⟩)
      · simp only [Function.comp_apply]
        rw [OddFivePorts.hat_value]
        simp only [Fin.val_succ]
        exact (FiveRimAnnulus.last_corner rotation d cyclic arity tri five _).1
      · simp only [Function.comp_apply]
        rw [OddFivePorts.free_value]
        have index : I (i,true) - 1 = (⟨2 * i.val + 1,by omega⟩ : Fin (2 * m + 5)) := by
          apply Fin.ext
          rw [Fin.val_sub_one_of_ne_zero nonzero]
          simp only [OddSingleSixIndices.slot,Fin.val_mk,ite_true]
          omega
        rw [← index]
        exact (FiveRimAnnulus.inner_corner rotation d cyclic arity tri five _).1
      · have index : I (i,true) = -1 := by
          apply Fin.ext
          simp only [OddSingleSixIndices.slot,Fin.val_mk,ite_true,Fin.val_neg,Fin.val_one,
            one_ne_zero,ite_false]
          omega
        change G.Adj (R (I (i,true))) (R 0)
        rw [index]
        have corner := Corner.rotate rotation tri
          (EvenWheelBoundaryReading.hub_corner rotation d cyclic arity (-1))
        simpa only [neg_add_cancel] using corner.1

abbrev Model := ClosedPairedFanConstant.graph (m := m + 2)
  (H := OddSingleSixPorts.graph (G := G) rotation d (m := m)) (P)

def iso : Model rotation d cyclic arity tri five sphere minimum ≃g G where
  toEquiv := equiv rotation d cyclic arity
  map_rel_iff' := by
    rintro (u | (_ | p)) (v | (_ | q))
    · rfl
    · change G.Adj u.val d.fst ↔ u = (P) (tip (m := m + 2)) ∨
        u = (P) (tip (m := m + 2)) ∨ u = (P) (tip (m := m + 2))
      simp only [or_self,Subtype.ext_iff]
      exact (G.adj_comm u.val d.fst).trans (hub_exterior rotation d cyclic arity u)
    · exact (G.adj_comm u.val (nativePetal rotation d q)).trans
        (petal_exterior rotation d cyclic arity tri five sphere minimum q u)
    · change G.Adj d.fst v.val ↔ v = (P) (tip (m := m + 2)) ∨
        v = (P) (tip (m := m + 2)) ∨ v = (P) (tip (m := m + 2))
      simp only [or_self,Subtype.ext_iff]
      exact hub_exterior rotation d cyclic arity v
    · exact iff_false_intro (G.loopless.irrefl _)
    · exact iff_true_intro (EvenWheelBoundaryReading.petal_adjacent rotation d _)
    · exact (petal_exterior rotation d cyclic arity tri five sphere minimum p v)
    · exact iff_true_intro (EvenWheelBoundaryReading.petal_adjacent rotation d _).symm
    · change G.Adj (R (I p)) (R (I q)) ↔ row p q
      rw [PuncturedStarGeometry.supplied rotation d sphere arity minimum five]
      exact OddSingleSixIndices.slot_row m p q

end
end FourColor.OddFiveModel
