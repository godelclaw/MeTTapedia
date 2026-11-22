import MettapediaFourColor.OddSingleSixRecognition

/-!
# Whole-graph recognition of every odd single-six fan

The entire original exterior is retained. Complete source stars determine
all attachments, and the actual chordless link determines the petal path.
Evaluation is an isomorphism of whole graphs, not only an internal shape.
-/
namespace FourColor.OddSingleSixModel

open SimpleGraph Equiv Equiv.Perm PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
open OddSingleSixPorts (Exterior keep)
open OddSingleSixRecognition (nativePetal ports)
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

omit [DecidableEq V] in
theorem petal_not_kept (p : Petal (m + 2)) :
    nativePetal rotation d p ∉ keep rotation d (m := m) := by
  intro kept
  have low := positive p
  let j : Fin (2 * m + 4) := ⟨(I p).val-1,by have := (I p).isLt; omega⟩
  have index : (⟨j.val + 1,by omega⟩ : Fin (2 * m + 5)) = I p := Fin.ext (by dsimp [j]; omega)
  exact kept.2 j (congrArg R index.symm)

def evaluate : Vertex (Exterior rotation d (m := m)) (m + 2) → V
  | .inl v => v.val
  | .inr none => d.fst
  | .inr (some p) => nativePetal rotation d p

variable (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = 2 * m + 5)

omit [DecidableEq V] in
include cyclic arity in
theorem evaluate_injective : Function.Injective (evaluate rotation d (m := m)) := by
  rintro (u | (_ | p)) (v | (_ | q)) same
  · exact congrArg Sum.inl (Subtype.ext same)
  · exact (u.property.1 same).elim
  · exact (petal_not_kept rotation d q
      ((show u.val = nativePetal rotation d q from same) ▸ u.property)).elim
  · exact (v.property.1 same.symm).elim
  · rfl
  · exact ((EvenWheelBoundaryReading.petal_adjacent rotation d _).ne same).elim
  · exact (petal_not_kept rotation d p
      ((show v.val = nativePetal rotation d p from same.symm) ▸ v.property)).elim
  · exact ((EvenWheelBoundaryReading.petal_adjacent rotation d _).ne same.symm).elim
  · have indices := EvenWheelBoundaryReading.petal_injective rotation d cyclic arity same
    exact congrArg (fun p => Sum.inr (some p)) (OddSingleSixIndices.slot_injective m indices)

omit [DecidableEq V] in
theorem evaluate_surjective : Function.Surjective (evaluate rotation d (m := m)) := by
  intro v
  by_cases hub : v = d.fst
  · exact ⟨.inr none,hub.symm⟩
  by_cases active : ∃ p : Petal (m + 2), nativePetal rotation d p = v
  · obtain ⟨p,same⟩ := active
    exact ⟨.inr (some p),same⟩
  · refine ⟨.inl ⟨v,hub,?_⟩,rfl⟩
    intro i same
    obtain ⟨p,index⟩ := OddSingleSixIndices.slot_covers m
      (⟨i.val + 1,by omega⟩ : Fin (2 * m + 5)) (by change 1 ≤ i.val + 1; omega)
    exact active ⟨p,(congrArg R index).trans same.symm⟩

def equiv : Vertex (Exterior rotation d (m := m)) (m + 2) ≃ V :=
  Equiv.ofBijective (evaluate rotation d (m := m))
    ⟨evaluate_injective rotation d cyclic arity,evaluate_surjective rotation d⟩

omit [DecidableEq V] in
include cyclic arity in
theorem hub_exterior (v : Exterior rotation d (m := m)) : G.Adj d.fst v.val ↔ v.val = R 0 := by
  constructor
  · intro edge
    obtain ⟨i,same⟩ := WheelNeighborhood.covers rotation d cyclic arity edge
    by_cases zero : i = 0
    · exact same.symm.trans (congrArg R zero)
    · let j : Fin (2 * m + 4) := ⟨i.val - 1,by have := i.isLt; omega⟩
      have index : (⟨j.val + 1,by omega⟩ : Fin (2 * m + 5)) = i := by
        apply Fin.ext
        have positive : 0 < i.val := by
          by_contra small
          exact zero (Fin.ext (by simp only [Fin.val_zero]; omega))
        dsimp [j]
        omega
      exact (v.property.2 j (same.symm.trans (congrArg R index.symm))).elim
  · intro same
    rw [same]
    exact EvenWheelBoundaryReading.petal_adjacent rotation d 0

variable (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 5), i ≠ 0 →
    G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m) i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (minimum : ∀ v, 5 ≤ G.degree v)

local notation "P" => ports rotation d (m := m) cyclic arity tri five six sphere minimum
local notation "B" => SingleSixRimStars.boundary rotation d cyclic arity tri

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
    rcases SingleSixRimStars.neighbours_five rotation d cyclic arity tri five six
      (I p) nonzero v.val edge with next | hub | previous | left | right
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
        rw [OddSingleSixPorts.hat_value]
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
        rw [OddSingleSixPorts.free_value]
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
        rw [OddSingleSixPorts.free_value]
        exact right
      · apply Or.inl
        apply Subtype.ext
        simp only [Function.comp_apply]
        rw [OddSingleSixPorts.hat_value]
        simp only [Fin.val_succ]
        exact right
  · rcases p with ⟨i,b⟩
    cases b
    · rintro (rfl | rfl | ⟨first,rfl⟩)
      · simp only [Function.comp_apply]
        rw [OddSingleSixPorts.hat_value]
        simp only [Fin.val_castSucc]
        have index : I (i,false) - 1 = (⟨2 * i.val,by omega⟩ : Fin (2 * m + 5)) := by
          apply Fin.ext
          rw [Fin.val_sub_one_of_ne_zero nonzero]
          simp only [OddSingleSixIndices.slot,Fin.val_mk,Bool.false_eq_true,ite_false]
          omega
        rw [← index]
        exact (SingleSixRimStars.inner_corner rotation d cyclic arity tri five six _ nonzero).1
      · simp only [Function.comp_apply]
        rw [OddSingleSixPorts.free_value]
        exact (SingleSixRimStars.last_corner rotation d cyclic arity tri five six _).1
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
        rw [OddSingleSixPorts.hat_value]
        simp only [Fin.val_succ]
        exact (SingleSixRimStars.last_corner rotation d cyclic arity tri five six _).1
      · simp only [Function.comp_apply]
        rw [OddSingleSixPorts.free_value]
        have index : I (i,true) - 1 = (⟨2 * i.val + 1,by omega⟩ : Fin (2 * m + 5)) := by
          apply Fin.ext
          rw [Fin.val_sub_one_of_ne_zero nonzero]
          simp only [OddSingleSixIndices.slot,Fin.val_mk,ite_true]
          omega
        rw [← index]
        exact (SingleSixRimStars.inner_corner rotation d cyclic arity tri five six _ nonzero).1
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

def iso : Model rotation d cyclic arity tri five six sphere minimum ≃g G where
  toEquiv := equiv rotation d cyclic arity
  map_rel_iff' := by
    rintro (u | (_ | p)) (v | (_ | q))
    · rfl
    · change G.Adj u.val d.fst ↔ u = (P) (tip (m := m + 2)) ∨
        u = (P) (tip (m := m + 2)) ∨ u = (P) (tip (m := m + 2))
      simp only [or_self,Subtype.ext_iff]
      exact (G.adj_comm u.val d.fst).trans (hub_exterior rotation d cyclic arity u)
    · exact (G.adj_comm u.val (nativePetal rotation d q)).trans
        (petal_exterior rotation d cyclic arity tri five six sphere minimum q u)
    · change G.Adj d.fst v.val ↔ v = (P) (tip (m := m + 2)) ∨
        v = (P) (tip (m := m + 2)) ∨ v = (P) (tip (m := m + 2))
      simp only [or_self,Subtype.ext_iff]
      exact hub_exterior rotation d cyclic arity v
    · exact iff_false_intro (G.loopless.irrefl _)
    · exact iff_true_intro (EvenWheelBoundaryReading.petal_adjacent rotation d _)
    · exact (petal_exterior rotation d cyclic arity tri five six sphere minimum p v)
    · exact iff_true_intro (EvenWheelBoundaryReading.petal_adjacent rotation d _).symm
    · change G.Adj (R (I p)) (R (I q)) ↔ row p q
      rw [SingleSixRimGeometry.supplied rotation d cyclic arity tri sphere minimum five six.le]
      exact OddSingleSixIndices.slot_row m p q

end
end FourColor.OddSingleSixModel
