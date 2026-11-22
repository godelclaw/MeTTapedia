import MettapediaFourColor.SingleSixOuterDisk
import MettapediaFourColor.ClosedPairedFanRepair
import MettapediaFourColor.GraphRotationTransport
import MettapediaFourColor.SingleExtraPortSeparation

/-!
# Actual ordered ports of an arbitrary odd single-six wheel

Retain the unique six-valent rim vertex and every original vertex outside
the hub and remaining petals. Its ordered boundary has one retained tip
followed by the actual outer vertices. Actual triangular faces supply the
short arms into the original hub collar, preserving joint complementary
component separation at every odd width at least five.
-/
namespace FourColor.OddSingleSixPorts

open SimpleGraph Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
open SingleSixRimStars (A boundary extra)
open ClosedPairedFanConstant

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 5) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 5), i ≠ 0 →
    G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m) i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (minimum : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => A rotation d (n := 2 * m)
local notation "B" => boundary rotation d cyclic arity tri

def keep : Set V := {v | v ≠ d.fst ∧
  ∀ i : Fin (2 * m + 4), v ≠ R ⟨i.val + 1,by omega⟩}
abbrev Exterior := ↥(keep rotation d (m := m))
abbrev graph := G.induce (keep rotation d (m := m))

omit [DecidableEq V] in
include cyclic arity in
theorem tip_kept : R 0 ∈ keep rotation d (m := m) := by
  refine ⟨(EvenWheelBoundaryReading.petal_adjacent rotation d 0).ne.symm,?_⟩
  intro i same
  have index := EvenWheelBoundaryReading.petal_injective rotation d cyclic arity same
  have value := congrArg Fin.val index
  change 0 = i.val + 1 at value
  omega

include five six sphere minimum in
theorem outer_kept (i : Fin (2 * m + 5)) : B i ∈ keep rotation d (m := m) :=
  ⟨SingleSixRimStars.boundary_ne_hub rotation d cyclic arity tri five six i,
    fun j => SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six
      sphere minimum i ⟨j.val + 1,by omega⟩⟩

include five six sphere minimum in
theorem extra_kept : extra rotation d cyclic arity tri ∈ keep rotation d (m := m) :=
  ⟨SingleSixRimStars.extra_ne_hub rotation d cyclic arity tri six,
    fun j => SingleSixRimStars.extra_ne_rim rotation d cyclic arity tri five six
      sphere minimum ⟨j.val + 1,by omega⟩⟩

def port : Fin (2 * m + 6) → Exterior rotation d (m := m) :=
  Fin.cases ⟨R 0,tip_kept rotation d cyclic arity⟩
    (fun i => ⟨B i,outer_kept rotation d cyclic arity tri five six sphere minimum i⟩)

def extraVertex : Exterior rotation d (m := m) :=
  ⟨extra rotation d cyclic arity tri,
    extra_kept rotation d cyclic arity tri five six sphere minimum⟩

local notation "P" => port rotation d cyclic arity tri five six sphere minimum

theorem tip_value : ((P) (tip (m := m + 2))).val = R 0 := rfl

theorem hat_value (i : Fin (m + 3)) :
    ((P) (hat (m := m + 2) i)).val = B ⟨2 * i.val,by omega⟩ := by
  have index : hat (m := m + 2) i = (⟨2 * i.val,by omega⟩ : Fin (2 * m + 5)).succ := Fin.ext rfl
  rw [index]
  rfl

theorem free_value (i : Fin (m + 2)) :
    ((P) (free (m := m + 2) i)).val = B ⟨2 * i.val + 1,by omega⟩ := by
  have index : free (m := m + 2) i =
      (⟨2 * i.val + 1,by omega⟩ : Fin (2 * m + 5)).succ := Fin.ext rfl
  rw [index]
  rfl

include degrees in
theorem injective : Function.Injective (P) := by
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun b => ?_) j
    · intro _; rfl
    · intro same
      exact (SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six
        sphere minimum b 0 (congrArg Subtype.val same).symm).elim
  · refine Fin.cases ?_ (fun b => ?_) j
    · intro same
      exact (SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six
        sphere minimum a 0 (congrArg Subtype.val same)).elim
    · intro same
      exact congrArg Fin.succ (SingleSixOuterRow.boundary_injective rotation d cyclic arity tri
        five six sphere minimum degrees (congrArg Subtype.val same))

abbrev Away := {v : V // v ≠ d.fst}
abbrev ambient := G.induce {v : V | v ≠ d.fst}

abbrev read : graph (G := G) rotation d (m := m) →g ambient (G := G) d where
  toFun v := ⟨v.val,v.property.1⟩
  map_rel' := fun edge => edge

abbrev rim (i : Fin (2 * m + 5)) : Away d :=
  ⟨R i,(EvenWheelBoundaryReading.petal_adjacent rotation d i).ne.symm⟩

def collar : FacialComponentBoundary.Collar (ambient (G := G) d) rotation (2 * m + 5) where
  centre := d.fst
  read := ⟨Subtype.val,fun edge => edge⟩
  read_injective := Subtype.val_injective
  outside := fun v => v.property
  port := rim rotation d
  port_injective := fun _ _ same =>
    EvenWheelBoundaryReading.petal_injective rotation d cyclic arity (congrArg Subtype.val same)
  edge := EvenWheelBoundaryReading.petal_adjacent rotation d
  turn := by
    intro i j distance
    have index : j = i + 1 := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one]
      rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      omega
    rw [index]
    exact (EvenWheelBoundaryReading.hub_corner rotation d cyclic arity i).2.2

def reading : SingleExtraPortSeparation.Reading
    (graph (G := G) rotation d (m := m)) (ambient (G := G) d) rotation (2 * m + 5) where
  large := by omega
  collar := collar rotation d cyclic arity
  read := read rotation d
  port := P
  first := rfl
  inner := by
    intro i positive w same
    have value := congrArg Subtype.val same
    let j : Fin (2 * m + 4) := ⟨i.val - 1,by have := i.isLt; omega⟩
    have index : (⟨j.val + 1,by omega⟩ : Fin (2 * m + 5)) = i := Fin.ext (by dsimp [j]; omega)
    exact w.property.2 j (value.symm.trans (congrArg R index.symm))
  before := by
    intro q positive bound
    let j : Fin (2 * m + 5) := ⟨q.val - 1,by have := q.isLt; omega⟩
    have index : j.succ = q := Fin.ext (by dsimp [j]; omega)
    have next : j + 1 = (⟨q.val,bound⟩ : Fin (2 * m + 5)) := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one,j]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    change G.Adj (R ⟨q.val,bound⟩) ((P) q).val
    have value : ((P) q).val = B j := by rw [← index]; rfl
    rw [value]
    rw [← next]
    exact (SingleSixRimStars.middle rotation d cyclic arity tri five six j).1.symm
  after := by
    intro q positive
    let j : Fin (2 * m + 5) := ⟨q.val - 1,by have := q.isLt; omega⟩
    have index : j.succ = q := Fin.ext (by dsimp [j]; omega)
    change G.Adj (R j) ((P) q).val
    rw [← index]
    exact (SingleSixRimStars.last_corner rotation d cyclic arity tri five six j).1

theorem separation : KempeBoundaryOrder.Separation
    (H := graph (G := G) rotation d (m := m)) (α := Color) (P) := by
  apply (reading rotation d cyclic arity tri five six sphere minimum).separation sphere.cyclic
    sphere.connected (GraphRotationTransport.planar_of_sphere rotation tri sphere)
  intro a b same
  apply Subtype.ext
  exact congrArg (fun z : Away d => z.val) same

end
end FourColor.OddSingleSixPorts
