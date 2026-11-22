import MettapediaFourColor.SingleSixEvenWheelGeometry
import MettapediaFourColor.AdjacentTipFanReconstruction

/-!
# Every even single-six rim supplies the actual adjacent-tip operation

The retained vertices are consecutive in the original cyclic link. All
other rim vertices form one even path, with exact paired free attachments
and independent alternate hats from the supplied outer disk. Complete
source stars determine the occurrence, retaining the entire exterior.
-/
namespace FourColor.SingleSixAdjacentFanSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation PairedFanReconstruction
open SingleSixRimStars (A boundary)
open SingleSixEvenWheelGeometry (rimSlot rimSlot_injective rimSlot_covers rimSlot_row)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 6) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 6), i ≠ 0 →
    G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m + 1) i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m + 1) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (minimum : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => A rotation d (n := 2 * m + 1)
local notation "B" => boundary rotation d cyclic arity tri
local notation "P" => SingleSixEvenWheelGeometry.petal rotation d (m := m)
local notation "H" => SingleSixEvenWheelGeometry.hat rotation d (m := m) cyclic arity tri
local notation "I" => rimSlot (m := m)

def free (i : Fin (m + 2)) : V := B ⟨2 * i.val + 2,by omega⟩

private theorem slot_positive (p : Petal (m + 2)) : 2 ≤ (I p).val := by
  rcases p with ⟨i,b⟩
  cases b <;> simp only [rimSlot,Fin.val_mk,Bool.false_eq_true,ite_false,ite_true] <;> omega

omit [DecidableEq V] in
include five six in
private theorem attachments (p : Petal (m + 2)) (v : V)
    (edge : G.Adj (P p) v) (away : v ≠ d.fst) (outside : ∀ q, v ≠ P q) :
    v ∈ Set.range H ∨ v = free rotation d cyclic arity tri p.1 ∨
      (p.2 = false ∧ p.1.val = 0 ∧ v = R 1) ∨
      (p.2 = true ∧ p.1.val + 1 = m + 2 ∧ v = R 0) := by
  have positive := slot_positive p
  have notZero : I p ≠ 0 := by
    intro equal
    have value : (I p).val = 0 := by
      simpa only [Fin.val_zero] using congrArg Fin.val equal
    omega
  rcases SingleSixRimStars.neighbours_five rotation d cyclic arity tri five six
    (I p) notZero v edge with next | hub | previous | left | right
  · rcases p with ⟨i,b⟩
    cases b
    · have index : I (i,false) + 1 = I (i,true) := by
        apply Fin.ext
        simp only [Fin.val_add,Fin.val_one,rimSlot,Fin.val_mk,
          Bool.false_eq_true,ite_false,ite_true]
        rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      exact (outside (i,true) (next.trans (congrArg R index))).elim
    · by_cases last : i.val + 1 = m + 2
      · have index : I (i,true) + 1 = 0 := by
          apply Fin.ext
          simp only [Fin.val_add,Fin.val_one,rimSlot,ite_true,Fin.val_zero]
          rw [show 2 * i.val + 2 + 1 + 1 = 2 * m + 6 by omega,Nat.mod_self]
        exact Or.inr (Or.inr (Or.inr ⟨rfl,last,next.trans (congrArg R index)⟩))
      · let j : Fin (m + 2) := ⟨i.val + 1,by have := i.isLt; omega⟩
        have index : I (i,true) + 1 = I (j,false) := by
          apply Fin.ext
          simp only [Fin.val_add,Fin.val_one,rimSlot,Fin.val_mk,j,
            Bool.false_eq_true,ite_false,ite_true]
          rw [Nat.mod_eq_of_lt (by have := j.isLt; dsimp only [j] at this; omega)]
          omega
        exact (outside (j,false) (next.trans (congrArg R index))).elim
  · exact (away hub).elim
  · rcases p with ⟨i,b⟩
    cases b
    · by_cases first : i.val = 0
      · have index : I (i,false) - 1 = 1 := by
          apply Fin.ext
          rw [Fin.val_sub_one_of_ne_zero notZero]
          simp only [rimSlot,Fin.val_mk,Bool.false_eq_true,ite_false,Fin.val_one]
          omega
        exact Or.inr (Or.inr (Or.inl ⟨rfl,first,previous.trans (congrArg R index)⟩))
      · let j : Fin (m + 2) := ⟨i.val - 1,by have := i.isLt; omega⟩
        have index : I (i,false) - 1 = I (j,true) := by
          apply Fin.ext
          rw [Fin.val_sub_one_of_ne_zero notZero]
          simp only [rimSlot,Fin.val_mk,j,Bool.false_eq_true,ite_false,ite_true]
          omega
        exact (outside (j,true) (previous.trans (congrArg R index))).elim
    · have index : I (i,true) - 1 = I (i,false) := by
        apply Fin.ext
        rw [Fin.val_sub_one_of_ne_zero notZero]
        simp only [rimSlot,Fin.val_mk,Bool.false_eq_true,ite_false,ite_true]
        omega
      exact (outside (i,false) (previous.trans (congrArg R index))).elim
  · rcases p with ⟨i,b⟩
    cases b
    · have index : I (i,false) - 1 = (⟨2 * i.val + 1,by omega⟩ : Fin (2*m+6)) := by
        apply Fin.ext
        rw [Fin.val_sub_one_of_ne_zero notZero]
        simp only [rimSlot,Fin.val_mk,Bool.false_eq_true,ite_false]
        omega
      refine Or.inl ⟨i.castSucc,?_⟩
      exact (left.trans (congrArg B index)).symm
    · have index : I (i,true) - 1 = (⟨2 * i.val + 2,by omega⟩ : Fin (2*m+6)) := by
        apply Fin.ext
        rw [Fin.val_sub_one_of_ne_zero notZero]
        simp only [rimSlot,Fin.val_mk,ite_true]
        omega
      exact Or.inr (Or.inl (left.trans (congrArg B index)))
  · rcases p with ⟨i,b⟩
    cases b
    · exact Or.inr (Or.inl (by simpa only [rimSlot,Bool.false_eq_true,ite_false,
        add_zero,free] using right))
    · refine Or.inl ⟨i.succ,?_⟩
      have index : I (i,true) = (⟨2 * i.succ.val + 1,by omega⟩ : Fin (2*m+6)) := by
        apply Fin.ext
        simp only [rimSlot,Fin.val_mk,ite_true,Fin.val_succ]
        omega
      exact (right.trans (congrArg B index)).symm

def occurrence : AdjacentTipFanOccurrence.Data G where
  pairs := m + 2
  positive := by omega
  hub := d.fst
  petal := P
  petal_injective := fun p q same => rimSlot_injective m
    (EvenWheelBoundaryReading.petal_injective rotation d cyclic arity same)
  hub_ne_petal := fun p => (EvenWheelBoundaryReading.petal_adjacent rotation d (I p)).ne
  start := R 1
  finish := R 0
  tips_adjacent := (SingleSixEvenWheelGeometry.tips_adjacent rotation d cyclic arity tri).symm
  hub_adj := by
    intro v
    constructor
    · intro edge
      obtain ⟨i,same⟩ := WheelNeighborhood.covers rotation d cyclic arity edge
      by_cases zero : i = 0
      · exact Or.inr (Or.inl (same.symm.trans (congrArg R zero)))
      by_cases one : i = 1
      · exact Or.inl (same.symm.trans (congrArg R one))
      have large : 2 ≤ i.val := by
        by_contra small
        have cases : i.val = 0 ∨ i.val = 1 := by omega
        rcases cases with atZero | atOne
        · exact zero (Fin.ext atZero)
        · exact one (Fin.ext (by simpa only [Fin.val_one] using atOne))
      obtain ⟨p,index⟩ := rimSlot_covers m i large
      exact Or.inr (Or.inr ⟨p,same.symm.trans (congrArg R index.symm)⟩)
    · rintro (rfl | rfl | ⟨p,rfl⟩)
      all_goals exact EvenWheelBoundaryReading.petal_adjacent rotation d _
  rim_adj := by
    intro p q
    change G.Adj (R (I p)) (R (I q)) ↔ row p q
    rw [SingleSixRimGeometry.supplied rotation d cyclic arity tri sphere minimum five six.le]
    exact rimSlot_row m p q
  hats := Set.range H
  hat_ne_hub := by
    rintro v ⟨i,rfl⟩
    exact SingleSixRimStars.boundary_ne_hub rotation d cyclic arity tri five six _
  hat_ne_petal := by
    rintro v ⟨i,rfl⟩ p
    exact SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six sphere minimum _ _
  independent := by
    rintro v ⟨i,rfl⟩ w ⟨j,rfl⟩
    exact SingleSixEvenWheelGeometry.hats_independent rotation d cyclic arity tri
      five six sphere minimum degrees i j
  hat_attached := by
    rintro v ⟨i,rfl⟩
    exact SingleSixEvenWheelGeometry.hat_attached rotation d cyclic arity tri five six i
  start_ne_hub := (EvenWheelBoundaryReading.petal_adjacent rotation d (1 : Fin (2*m+6))).ne.symm
  finish_ne_hub := (EvenWheelBoundaryReading.petal_adjacent rotation d (0 : Fin (2*m+6))).ne.symm
  start_ne_petal := by
    intro p same
    have index := EvenWheelBoundaryReading.petal_injective rotation d cyclic arity same
    have value := congrArg Fin.val index
    have bound := slot_positive p
    simp only [Fin.val_one] at value
    omega
  finish_ne_petal := by
    intro p same
    have index := EvenWheelBoundaryReading.petal_injective rotation d cyclic arity same
    have value := congrArg Fin.val index
    have bound := slot_positive p
    simp only [Fin.val_zero] at value
    omega
  start_not_hat := by
    rintro ⟨i,same⟩
    exact SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six sphere minimum
      ⟨2*i.val+1,by omega⟩ 1 same
  finish_not_hat := by
    rintro ⟨i,same⟩
    exact SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six sphere minimum
      ⟨2*i.val+1,by omega⟩ 0 same
  free := free rotation d cyclic arity tri
  free_ne_hub := fun i =>
    SingleSixRimStars.boundary_ne_hub rotation d cyclic arity tri five six _
  free_ne_petal := fun i p => SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri
    five six sphere minimum _ _
  free_not_hat := by
    rintro i ⟨j,same⟩
    have index := SingleSixOuterRow.boundary_injective rotation d cyclic arity tri
      five six sphere minimum degrees same
    have value := congrArg Fin.val index
    change 2 * j.val + 1 = 2 * i.val + 2 at value
    omega
  free_adj := by
    intro i
    have edge := (SingleSixRimStars.last_corner rotation d cyclic arity tri five six
      (I (i,false))).1
    simpa only [SingleSixEvenWheelGeometry.petal,rimSlot,Bool.false_eq_true,ite_false,
      add_zero,free] using edge
  attachments := attachments rotation d cyclic arity tri five six

theorem reconstruct
    (C : (occurrence rotation d cyclic arity tri five six sphere minimum degrees).source.Coloring
      Color) :
    ∃ full : G.Coloring Color, ∀ v,
      (∀ p, v ≠ P p) → full v =
        C ((occurrence rotation d cyclic arity tri five six sphere minimum degrees).quotient v) :=
  AdjacentTipFanReconstruction.reconstruct
    (occurrence rotation d cyclic arity tri five six sphere minimum degrees) C

end
end FourColor.SingleSixAdjacentFanSupply
