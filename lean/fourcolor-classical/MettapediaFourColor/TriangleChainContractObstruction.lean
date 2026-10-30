import MettapediaFourColor.TriangleChainResidualInputs
import MettapediaFourColor.ConfigurationContractRepair

/-!
# An inherited contract can obstruct a second boundary-triangle descent

The R394 to R377 contract has an actual complete assignment. Retaining
that same contract on R360 identifies both ends of an unselected edge.
No complete contracted field exists there, and the native contraction
checker rejects it. This concerns the specified chain and contract; it
is not an impossibility theorem for other repairs of R360.
-/

namespace FourColor.TriangleChainContractObstruction

open Color TriangleChainResidualInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision
set_option maxRecDepth 32768

/-- Equalities through one contracted vertex cannot cross an unmarked edge. -/
theorem no_assignment_of_unselected_triangle {V : Type*}
    (G : SimpleGraph V) (marked : V → V → Prop) (a b c : V)
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (off : ¬ marked a b) (left : marked a c) (right : marked b c) :
    ¬ Nonempty (Assignment G marked) := by
  rintro ⟨k⟩
  apply off
  apply (k.property a b ab).mp
  exact ((k.property a c ac).mpr left).trans ((k.property b c bc).mpr right).symm

def marked360 (x y : Fin 20) : Prop :=
  (x = 5 ∧ y = 15) ∨ (x = 15 ∧ y = 5) ∨
  (x = 6 ∧ y = 15) ∨ (x = 15 ∧ y = 6) ∨
  (x = 12 ∧ y = 15) ∨ (x = 15 ∧ y = 12)
instance (x y) : Decidable (marked360 x y) := by unfold marked360; infer_instance

theorem marks360 : ∀ d : Fin 90,
    marked360 (vertex360 d) (vertex360 (table360.map.edge d)) ↔
      d ∈ table360.map.insertE darts360 := by decide +kernel

theorem source360 (et : List Color) :
    (cfmap selected360).map.CcRingTrace (cfcontract selected360)
      (cfring selected360).reverse et ↔
      ContractTrace graph360 marked360 boundary360.reverse et := by
  rw [contractTrace360]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces360 marked360 darts360
      marks360).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces360 marked360 darts360
      marks360 k,hk⟩


def marked377 (x y : Fin 21) : Prop :=
  (x = 5 ∧ y = 16) ∨ (x = 16 ∧ y = 5) ∨
  (x = 7 ∧ y = 16) ∨ (x = 16 ∧ y = 7) ∨
  (x = 13 ∧ y = 16) ∨ (x = 16 ∧ y = 13)
instance (x y) : Decidable (marked377 x y) := by unfold marked377; infer_instance

theorem marks377 : ∀ d : Fin 94,
    marked377 (vertex377 d) (vertex377 (table377.map.edge d)) ↔
      d ∈ table377.map.insertE darts377 := by decide +kernel

theorem source377 (et : List Color) :
    (cfmap selected377).map.CcRingTrace (cfcontract selected377)
      (cfring selected377).reverse et ↔
      ContractTrace graph377 marked377 boundary377.reverse et := by
  rw [contractTrace377]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces377 marked377 darts377
      marks377).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces377 marked377 darts377
      marks377 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def vertices360_377 : Option (Fin 20) ≃ Fin 21 where
  toFun
    | none => 6
    | some i => ConfigurationTable.lookup "ABCDEFHIJKLMNOPQRSTU" i
  invFun i := if i = 6 then none else
    some (ConfigurationTable.lookup "ABCDEFAGHIJKLMNOPQRST" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion360_377 : (subdivide graph360 5 6 15) ≃g graph377 where
  toEquiv := vertices360_377
  map_rel_iff' := by decide +kernel

theorem triangle360_377 :
    (56 : Fin 90) ∈ ring360 ∧ table360.map.edge 56 = 57 ∧
      IsCyclicChain (fun x y => y = table360.map.node x) [57, 71, 58] ∧
      [57, 71, 58].map vertex360 = [6, 15, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks360_377 : ∀ x y : Option (Fin 20),
    lifted marked360 x y ↔ marked377 (insertion360_377 x) (insertion360_377 y) := by
  decide +kernel

def tail360_377 : List (Fin 20) := [7, 8, 9, 10, 11, 0, 1, 2, 3, 4]

theorem lower360_377 : boundary360.reverse.rotate 5 =
    5 :: 6 :: tail360_377 := by decide +kernel

theorem upper360_377 :
    ((BoundaryTriangleRepair.ports (5 : Fin 20) 6 tail360_377).map
      insertion360_377).rotate 8 = boundary377.reverse := by decide +kernel


def field377 : Fin 21 → Color :=
  ![c2, c1, c2, c0, c2, c0, c1, c0, c3, c2, c1, c2, c0, c0, c1, c3, c0, c2, c1, c0, c1]

def assignment377 : Assignment graph377 marked377 :=
  ⟨field377, by decide +kernel⟩

/-- The starting contracted map has a complete field, not merely marginals. -/
theorem parent_source :
    (cfmap selected377).map.CcRingTrace (cfcontract selected377)
      (cfring selected377).reverse (trace (boundary377.reverse.map field377)) := by
  exact (source377 _).mpr ⟨assignment377,rfl⟩

/-- In one-based configuration numbering, edges 6--16 and 7--16
are contracted, but the new edge 6--7 is not. -/
theorem no_child_assignment : ¬ Nonempty (Assignment graph360 marked360) := by
  apply no_assignment_of_unselected_triangle graph360 marked360 5 6 15
  all_goals decide +kernel

theorem no_child_trace (ports : List (Fin 20)) (et : List Color) :
    ¬ ContractTrace graph360 marked360 ports et := by
  rintro ⟨k,_⟩
  exact no_child_assignment ⟨k⟩

/-- The obstruction also holds for the original native hypermap semantics. -/
theorem no_native_child_source (et : List Color) :
    ¬ (cfmap selected360).map.CcRingTrace (cfcontract selected360)
      (cfring selected360).reverse et := by
  intro h
  exact no_child_trace _ _ ((source360 et).mp h)

end FourColor.TriangleChainContractObstruction
