import MettapediaFourColor.TriangleChainAInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Grp11_00
import FourColor.Bulk.Cfg.Grp11_01
import FourColor.Bulk.Cfg.Grp13_06
import FourColor.Bulk.Cfg.Grp14_07
import FourColor.Bulk.Cfg.Grp13_10
import FourColor.Bulk.Cfg.Grp13_17

/-!
# Composable repairs by deleting an unselected boundary triangle

Each lower configuration inherits a retained upper repair through the
same boundary-triangle theorem. Complete contracted assignments and the
joint relation of one common exterior survive the transport. No independent
lower colouring certificate is used.
-/

namespace FourColor.TriangleChainARepair

open Color TriangleChainAInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision
set_option maxRecDepth 32768


def marked029 (x y : Fin 17) : Prop :=
  (x = 0 ∧ y = 10) ∨ (x = 10 ∧ y = 0) ∨
  (x = 2 ∧ y = 12) ∨ (x = 12 ∧ y = 2) ∨
  (x = 4 ∧ y = 12) ∨ (x = 12 ∧ y = 4) ∨
  (x = 6 ∧ y = 10) ∨ (x = 10 ∧ y = 6)
instance (x y) : Decidable (marked029 x y) := by unfold marked029; infer_instance

theorem marks029 : ∀ d : Fin 76,
    marked029 (vertex029 d) (vertex029 (table029.map.edge d)) ↔
      d ∈ table029.map.insertE darts029 := by decide +kernel

theorem source029 (et : List Color) :
    (cfmap selected029).map.CcRingTrace (cfcontract selected029)
      (cfring selected029).reverse et ↔
      ContractTrace graph029 marked029 boundary029.reverse et := by
  rw [contractTrace029]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces029 marked029 darts029
      marks029).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces029 marked029 darts029
      marks029 k,hk⟩


def marked040 (x y : Fin 18) : Prop :=
  (x = 0 ∧ y = 11) ∨ (x = 11 ∧ y = 0) ∨
  (x = 2 ∧ y = 13) ∨ (x = 13 ∧ y = 2) ∨
  (x = 4 ∧ y = 13) ∨ (x = 13 ∧ y = 4) ∨
  (x = 6 ∧ y = 11) ∨ (x = 11 ∧ y = 6)
instance (x y) : Decidable (marked040 x y) := by unfold marked040; infer_instance

theorem marks040 : ∀ d : Fin 80,
    marked040 (vertex040 d) (vertex040 (table040.map.edge d)) ↔
      d ∈ table040.map.insertE darts040 := by decide +kernel

theorem source040 (et : List Color) :
    (cfmap selected040).map.CcRingTrace (cfcontract selected040)
      (cfring selected040).reverse et ↔
      ContractTrace graph040 marked040 boundary040.reverse et := by
  rw [contractTrace040]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces040 marked040 darts040
      marks040).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces040 marked040 darts040
      marks040 k,hk⟩


def marked097 (x y : Fin 20) : Prop :=
  (x = 12 ∧ y = 17) ∨ (x = 17 ∧ y = 12)
instance (x y) : Decidable (marked097 x y) := by unfold marked097; infer_instance

theorem marks097 : ∀ d : Fin 90,
    marked097 (vertex097 d) (vertex097 (table097.map.edge d)) ↔
      d ∈ table097.map.insertE darts097 := by decide +kernel

theorem source097 (et : List Color) :
    (cfmap selected097).map.CcRingTrace (cfcontract selected097)
      (cfring selected097).reverse et ↔
      ContractTrace graph097 marked097 boundary097.reverse et := by
  rw [contractTrace097]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces097 marked097 darts097
      marks097).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces097 marked097 darts097
      marks097 k,hk⟩


def marked098 (x y : Fin 20) : Prop :=
  (x = 12 ∧ y = 17) ∨ (x = 17 ∧ y = 12)
instance (x y) : Decidable (marked098 x y) := by unfold marked098; infer_instance

theorem marks098 : ∀ d : Fin 90,
    marked098 (vertex098 d) (vertex098 (table098.map.edge d)) ↔
      d ∈ table098.map.insertE darts098 := by decide +kernel

theorem source098 (et : List Color) :
    (cfmap selected098).map.CcRingTrace (cfcontract selected098)
      (cfring selected098).reverse et ↔
      ContractTrace graph098 marked098 boundary098.reverse et := by
  rw [contractTrace098]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces098 marked098 darts098
      marks098).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces098 marked098 darts098
      marks098 k,hk⟩


def marked117 (x y : Fin 17) : Prop :=
  (x = 13 ∧ y = 14) ∨ (x = 14 ∧ y = 13)
instance (x y) : Decidable (marked117 x y) := by unfold marked117; infer_instance

theorem marks117 : ∀ d : Fin 76,
    marked117 (vertex117 d) (vertex117 (table117.map.edge d)) ↔
      d ∈ table117.map.insertE darts117 := by decide +kernel

theorem source117 (et : List Color) :
    (cfmap selected117).map.CcRingTrace (cfcontract selected117)
      (cfring selected117).reverse et ↔
      ContractTrace graph117 marked117 boundary117.reverse et := by
  rw [contractTrace117]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces117 marked117 darts117
      marks117).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces117 marked117 darts117
      marks117 k,hk⟩


def marked135 (x y : Fin 18) : Prop :=
  (x = 13 ∧ y = 14) ∨ (x = 14 ∧ y = 13)
instance (x y) : Decidable (marked135 x y) := by unfold marked135; infer_instance

theorem marks135 : ∀ d : Fin 80,
    marked135 (vertex135 d) (vertex135 (table135.map.edge d)) ↔
      d ∈ table135.map.insertE darts135 := by decide +kernel

theorem source135 (et : List Color) :
    (cfmap selected135).map.CcRingTrace (cfcontract selected135)
      (cfring selected135).reverse et ↔
      ContractTrace graph135 marked135 boundary135.reverse et := by
  rw [contractTrace135]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces135 marked135 darts135
      marks135).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces135 marked135 darts135
      marks135 k,hk⟩


def marked179 (x y : Fin 20) : Prop :=
  (x = 12 ∧ y = 17) ∨ (x = 17 ∧ y = 12)
instance (x y) : Decidable (marked179 x y) := by unfold marked179; infer_instance

theorem marks179 : ∀ d : Fin 90,
    marked179 (vertex179 d) (vertex179 (table179.map.edge d)) ↔
      d ∈ table179.map.insertE darts179 := by decide +kernel

theorem source179 (et : List Color) :
    (cfmap selected179).map.CcRingTrace (cfcontract selected179)
      (cfring selected179).reverse et ↔
      ContractTrace graph179 marked179 boundary179.reverse et := by
  rw [contractTrace179]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces179 marked179 darts179
      marks179).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces179 marked179 darts179
      marks179 k,hk⟩


def marked218 (x y : Fin 21) : Prop :=
  (x = 13 ∧ y = 18) ∨ (x = 18 ∧ y = 13)
instance (x y) : Decidable (marked218 x y) := by unfold marked218; infer_instance

theorem marks218 : ∀ d : Fin 94,
    marked218 (vertex218 d) (vertex218 (table218.map.edge d)) ↔
      d ∈ table218.map.insertE darts218 := by decide +kernel

theorem source218 (et : List Color) :
    (cfmap selected218).map.CcRingTrace (cfcontract selected218)
      (cfring selected218).reverse et ↔
      ContractTrace graph218 marked218 boundary218.reverse et := by
  rw [contractTrace218]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces218 marked218 darts218
      marks218).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces218 marked218 darts218
      marks218 k,hk⟩


def marked267 (x y : Fin 22) : Prop :=
  (x = 18 ∧ y = 19) ∨ (x = 19 ∧ y = 18)
instance (x y) : Decidable (marked267 x y) := by unfold marked267; infer_instance

theorem marks267 : ∀ d : Fin 100,
    marked267 (vertex267 d) (vertex267 (table267.map.edge d)) ↔
      d ∈ table267.map.insertE darts267 := by decide +kernel

theorem source267 (et : List Color) :
    (cfmap selected267).map.CcRingTrace (cfcontract selected267)
      (cfring selected267).reverse et ↔
      ContractTrace graph267 marked267 boundary267.reverse et := by
  rw [contractTrace267]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces267 marked267 darts267
      marks267).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces267 marked267 darts267
      marks267 k,hk⟩


def marked284 (x y : Fin 23) : Prop :=
  (x = 19 ∧ y = 20) ∨ (x = 20 ∧ y = 19)
instance (x y) : Decidable (marked284 x y) := by unfold marked284; infer_instance

theorem marks284 : ∀ d : Fin 104,
    marked284 (vertex284 d) (vertex284 (table284.map.edge d)) ↔
      d ∈ table284.map.insertE darts284 := by decide +kernel

theorem source284 (et : List Color) :
    (cfmap selected284).map.CcRingTrace (cfcontract selected284)
      (cfring selected284).reverse et ↔
      ContractTrace graph284 marked284 boundary284.reverse et := by
  rw [contractTrace284]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces284 marked284 darts284
      marks284).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces284 marked284 darts284
      marks284 k,hk⟩


def marked406 (x y : Fin 21) : Prop :=
  (x = 12 ∧ y = 15) ∨ (x = 15 ∧ y = 12)
instance (x y) : Decidable (marked406 x y) := by unfold marked406; infer_instance

theorem marks406 : ∀ d : Fin 96,
    marked406 (vertex406 d) (vertex406 (table406.map.edge d)) ↔
      d ∈ table406.map.insertE darts406 := by decide +kernel

theorem source406 (et : List Color) :
    (cfmap selected406).map.CcRingTrace (cfcontract selected406)
      (cfring selected406).reverse et ↔
      ContractTrace graph406 marked406 boundary406.reverse et := by
  rw [contractTrace406]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces406 marked406 darts406
      marks406).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces406 marked406 darts406
      marks406 k,hk⟩


def marked438 (x y : Fin 22) : Prop :=
  (x = 13 ∧ y = 15) ∨ (x = 15 ∧ y = 13)
instance (x y) : Decidable (marked438 x y) := by unfold marked438; infer_instance

theorem marks438 : ∀ d : Fin 100,
    marked438 (vertex438 d) (vertex438 (table438.map.edge d)) ↔
      d ∈ table438.map.insertE darts438 := by decide +kernel

theorem source438 (et : List Color) :
    (cfmap selected438).map.CcRingTrace (cfcontract selected438)
      (cfring selected438).reverse et ↔
      ContractTrace graph438 marked438 boundary438.reverse et := by
  rw [contractTrace438]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces438 marked438 darts438
      marks438).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces438 marked438 darts438
      marks438 k,hk⟩


def marked624 (x y : Fin 20) : Prop :=
  (x = 7 ∧ y = 17) ∨ (x = 17 ∧ y = 7) ∨
  (x = 9 ∧ y = 17) ∨ (x = 17 ∧ y = 9) ∨
  (x = 12 ∧ y = 17) ∨ (x = 17 ∧ y = 12)
instance (x y) : Decidable (marked624 x y) := by unfold marked624; infer_instance

theorem marks624 : ∀ d : Fin 90,
    marked624 (vertex624 d) (vertex624 (table624.map.edge d)) ↔
      d ∈ table624.map.insertE darts624 := by decide +kernel

theorem source624 (et : List Color) :
    (cfmap selected624).map.CcRingTrace (cfcontract selected624)
      (cfring selected624).reverse et ↔
      ContractTrace graph624 marked624 boundary624.reverse et := by
  rw [contractTrace624]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces624 marked624 darts624
      marks624).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces624 marked624 darts624
      marks624 k,hk⟩


def marked625 (x y : Fin 21) : Prop :=
  (x = 7 ∧ y = 18) ∨ (x = 18 ∧ y = 7) ∨
  (x = 9 ∧ y = 18) ∨ (x = 18 ∧ y = 9) ∨
  (x = 13 ∧ y = 18) ∨ (x = 18 ∧ y = 13)
instance (x y) : Decidable (marked625 x y) := by unfold marked625; infer_instance

theorem marks625 : ∀ d : Fin 94,
    marked625 (vertex625 d) (vertex625 (table625.map.edge d)) ↔
      d ∈ table625.map.insertE darts625 := by decide +kernel

theorem source625 (et : List Color) :
    (cfmap selected625).map.CcRingTrace (cfcontract selected625)
      (cfring selected625).reverse et ↔
      ContractTrace graph625 marked625 boundary625.reverse et := by
  rw [contractTrace625]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces625 marked625 darts625
      marks625).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces625 marked625 darts625
      marks625 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def vertices097_218 : Option (Fin 20) ≃ Fin 21 where
  toFun
    | none => 12
    | some i => ConfigurationTable.lookup "ABCDEFGHIJKLNOPQRSTU" i
  invFun i := if i = 12 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIJKLAMNOPQRST" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion097_218 : (subdivide graph097 0 11 18) ≃g graph218 where
  toEquiv := vertices097_218
  map_rel_iff' := by decide +kernel

theorem triangle097_218 :
    (52 : Fin 90) ∈ ring097 ∧ table097.map.edge 52 = 53 ∧
      IsCyclicChain (fun x y => y = table097.map.node x) [53, 61, 54] ∧
      [53, 61, 54].map vertex097 = [11, 18, 0] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks097_218 : ∀ x y : Option (Fin 20),
    lifted marked097 x y ↔ marked218 (insertion097_218 x) (insertion097_218 y) := by
  decide +kernel

def tail097_218 : List (Fin 20) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1]

theorem lower097_218 : boundary097.reverse.rotate 3 =
    0 :: 11 :: tail097_218 := by decide +kernel

theorem upper097_218 :
    ((BoundaryTriangleRepair.ports (0 : Fin 20) 11 tail097_218).map
      insertion097_218).reverse.rotate 0 = boundary218.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend097_218
    (repair : RepairsContract graph218 marked218 boundary218.reverse) :
    RepairsContract graph097 marked097 boundary097.reverse := by
  apply rotate_back _ _ _ 3
  rw [lower097_218]
  apply descent graph097 marked097 0 11 18 tail097_218
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion097_218
    (lifted marked097) marked218 marks097_218
    _ _ 0 upper097_218 repair


def vertices098_218 : Option (Fin 20) ≃ Fin 21 where
  toFun
    | none => 8
    | some i => ConfigurationTable.lookup "ABCDEFGHJKLMNOPQRSTU" i
  invFun i := if i = 8 then none else
    some (ConfigurationTable.lookup "ABCDEFGHAIJKLMNOPQRST" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion098_218 : (subdivide graph098 7 8 17) ≃g graph218 where
  toEquiv := vertices098_218
  map_rel_iff' := by decide +kernel

theorem triangle098_218 :
    (48 : Fin 90) ∈ ring098 ∧ table098.map.edge 48 = 49 ∧
      IsCyclicChain (fun x y => y = table098.map.node x) [49, 57, 50] ∧
      [49, 57, 50].map vertex098 = [8, 17, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks098_218 : ∀ x y : Option (Fin 20),
    lifted marked098 x y ↔ marked218 (insertion098_218 x) (insertion098_218 y) := by
  decide +kernel

def tail098_218 : List (Fin 20) := [9, 10, 11, 0, 1, 2, 3, 4, 5, 6]

theorem lower098_218 : boundary098.reverse.rotate 6 =
    7 :: 8 :: tail098_218 := by decide +kernel

theorem upper098_218 :
    ((BoundaryTriangleRepair.ports (7 : Fin 20) 8 tail098_218).map
      insertion098_218).rotate 7 = boundary218.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend098_218
    (repair : RepairsContract graph218 marked218 boundary218.reverse) :
    RepairsContract graph098 marked098 boundary098.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower098_218]
  apply descent graph098 marked098 7 8 17 tail098_218
    (by decide +kernel) (by decide +kernel)
  exact transport insertion098_218
    (lifted marked098) marked218 marks098_218
    _ _ 7 upper098_218 repair


def vertices179_218 : Option (Fin 20) ≃ Fin 21 where
  toFun
    | none => 2
    | some i => ConfigurationTable.lookup "ABDEFGHIJKLMNOPQRSTU" i
  invFun i := if i = 2 then none else
    some (ConfigurationTable.lookup "ABACDEFGHIJKLMNOPQRST" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion179_218 : (subdivide graph179 1 2 14) ≃g graph218 where
  toEquiv := vertices179_218
  map_rel_iff' := by decide +kernel

theorem triangle179_218 :
    (18 : Fin 90) ∈ ring179 ∧ table179.map.edge 18 = 19 ∧
      IsCyclicChain (fun x y => y = table179.map.node x) [19, 27, 20] ∧
      [19, 27, 20].map vertex179 = [2, 14, 1] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks179_218 : ∀ x y : Option (Fin 20),
    lifted marked179 x y ↔ marked218 (insertion179_218 x) (insertion179_218 y) := by
  decide +kernel

def tail179_218 : List (Fin 20) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 0]

theorem lower179_218 : boundary179.reverse.rotate 11 =
    1 :: 2 :: tail179_218 := by decide +kernel

theorem upper179_218 :
    ((BoundaryTriangleRepair.ports (1 : Fin 20) 2 tail179_218).map
      insertion179_218).rotate 0 = boundary218.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend179_218
    (repair : RepairsContract graph218 marked218 boundary218.reverse) :
    RepairsContract graph179 marked179 boundary179.reverse := by
  apply rotate_back _ _ _ 11
  rw [lower179_218]
  apply descent graph179 marked179 1 2 14 tail179_218
    (by decide +kernel) (by decide +kernel)
  exact transport insertion179_218
    (lifted marked179) marked218 marks179_218
    _ _ 0 upper179_218 repair


def vertices029_040 : Option (Fin 17) ≃ Fin 18 where
  toFun
    | none => 10
    | some i => ConfigurationTable.lookup "GFEDCBAJIHLONMQPR" i
  invFun i := if i = 10 then none else
    some (ConfigurationTable.lookup "GFEDCBAJIHAKNMLPOQ" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion029_040 : (subdivide graph029 6 7 14) ≃g graph040 where
  toEquiv := vertices029_040
  map_rel_iff' := by decide +kernel

theorem triangle029_040 :
    (37 : Fin 76) ∈ ring029 ∧ table029.map.edge 37 = 36 ∧
      IsCyclicChain (fun x y => y = table029.map.node x) [36, 35, 61] ∧
      [36, 35, 61].map vertex029 = [7, 14, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks029_040 : ∀ x y : Option (Fin 17),
    lifted marked029 x y ↔ marked040 (insertion029_040 x) (insertion029_040 y) := by
  decide +kernel

def tail029_040 : List (Fin 17) := [8, 9, 0, 1, 2, 3, 4, 5]

theorem lower029_040 : boundary029.reverse.rotate 6 =
    6 :: 7 :: tail029_040 := by decide +kernel

theorem upper029_040 :
    ((BoundaryTriangleRepair.ports (6 : Fin 17) 7 tail029_040).map
      insertion029_040).reverse.rotate 8 = boundary040.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend029_040
    (repair : RepairsContract graph040 marked040 boundary040.reverse) :
    RepairsContract graph029 marked029 boundary029.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower029_040]
  apply descent graph029 marked029 6 7 14 tail029_040
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion029_040
    (lifted marked029) marked040 marks029_040
    _ _ 8 upper029_040 repair


def vertices117_135 : Option (Fin 17) ≃ Fin 18 where
  toFun
    | none => 10
    | some i => ConfigurationTable.lookup "JABCDEFGHILQMNOPR" i
  invFun i := if i = 10 then none else
    some (ConfigurationTable.lookup "BCDEFGHIJAAKMNOPLQ" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion117_135 : (subdivide graph117 1 0 11) ≃g graph135 where
  toEquiv := vertices117_135
  map_rel_iff' := by decide +kernel

theorem triangle117_135 :
    (42 : Fin 76) ∈ ring117 ∧ table117.map.edge 42 = 43 ∧
      IsCyclicChain (fun x y => y = table117.map.node x) [43, 51, 44] ∧
      [43, 51, 44].map vertex117 = [0, 11, 1] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks117_135 : ∀ x y : Option (Fin 17),
    lifted marked117 x y ↔ marked135 (insertion117_135 x) (insertion117_135 y) := by
  decide +kernel

def tail117_135 : List (Fin 17) := [9, 8, 7, 6, 5, 4, 3, 2]

theorem lower117_135 : boundary117.reverse.rotate 9 =
    1 :: 0 :: tail117_135 := by decide +kernel

theorem upper117_135 :
    ((BoundaryTriangleRepair.ports (1 : Fin 17) 0 tail117_135).map
      insertion117_135).rotate 8 = boundary135.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend117_135
    (repair : RepairsContract graph135 marked135 boundary135.reverse) :
    RepairsContract graph117 marked117 boundary117.reverse := by
  apply rotate_back _ _ _ 9
  rw [lower117_135]
  apply descent graph117 marked117 1 0 11 tail117_135
    (by decide +kernel) (by decide +kernel)
  exact transport insertion117_135
    (lifted marked117) marked135 marks117_135
    _ _ 8 upper117_135 repair


def vertices267_284 : Option (Fin 22) ≃ Fin 23 where
  toFun
    | none => 8
    | some i => ConfigurationTable.lookup "ABCDEFGHJKLMNOPQRSTUVW" i
  invFun i := if i = 8 then none else
    some (ConfigurationTable.lookup "ABCDEFGHAIJKLMNOPQRSTUV" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion267_284 : (subdivide graph267 7 8 19) ≃g graph284 where
  toEquiv := vertices267_284
  map_rel_iff' := by decide +kernel

theorem triangle267_284 :
    (34 : Fin 100) ∈ ring267 ∧ table267.map.edge 34 = 35 ∧
      IsCyclicChain (fun x y => y = table267.map.node x) [35, 43, 36] ∧
      [35, 43, 36].map vertex267 = [8, 19, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks267_284 : ∀ x y : Option (Fin 22),
    lifted marked267 x y ↔ marked284 (insertion267_284 x) (insertion267_284 y) := by
  decide +kernel

def tail267_284 : List (Fin 22) := [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6]

theorem lower267_284 : boundary267.reverse.rotate 6 =
    7 :: 8 :: tail267_284 := by decide +kernel

theorem upper267_284 :
    ((BoundaryTriangleRepair.ports (7 : Fin 22) 8 tail267_284).map
      insertion267_284).rotate 8 = boundary284.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend267_284
    (repair : RepairsContract graph284 marked284 boundary284.reverse) :
    RepairsContract graph267 marked267 boundary267.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower267_284]
  apply descent graph267 marked267 7 8 19 tail267_284
    (by decide +kernel) (by decide +kernel)
  exact transport insertion267_284
    (lifted marked267) marked284 marks267_284
    _ _ 8 upper267_284 repair


def vertices406_438 : Option (Fin 21) ≃ Fin 22 where
  toFun
    | none => 4
    | some i => ConfigurationTable.lookup "HGFDCBAMLKJINRQPOTSUV" i
  invFun i := if i = 4 then none else
    some (ConfigurationTable.lookup "GFEDACBALKJIHMQPONSRTU" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion406_438 : (subdivide graph406 2 3 14) ≃g graph438 where
  toEquiv := vertices406_438
  map_rel_iff' := by decide +kernel

theorem triangle406_438 :
    (12 : Fin 96) ∈ ring406 ∧ table406.map.edge 12 = 13 ∧
      IsCyclicChain (fun x y => y = table406.map.node x) [13, 23, 14] ∧
      [13, 23, 14].map vertex406 = [3, 14, 2] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks406_438 : ∀ x y : Option (Fin 21),
    lifted marked406 x y ↔ marked438 (insertion406_438 x) (insertion406_438 y) := by
  decide +kernel

def tail406_438 : List (Fin 21) := [4, 5, 6, 7, 8, 9, 10, 11, 0, 1]

theorem lower406_438 : boundary406.reverse.rotate 2 =
    2 :: 3 :: tail406_438 := by decide +kernel

theorem upper406_438 :
    ((BoundaryTriangleRepair.ports (2 : Fin 21) 3 tail406_438).map
      insertion406_438).rotate 7 = boundary438.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend406_438
    (repair : RepairsContract graph438 marked438 boundary438.reverse) :
    RepairsContract graph406 marked406 boundary406.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower406_438]
  apply descent graph406 marked406 2 3 14 tail406_438
    (by decide +kernel) (by decide +kernel)
  exact transport insertion406_438
    (lifted marked406) marked438 marks406_438
    _ _ 7 upper406_438 repair


def vertices624_625 : Option (Fin 20) ≃ Fin 21 where
  toFun
    | none => 10
    | some i => ConfigurationTable.lookup "ABCDEFGHIJLMNOPQRSTU" i
  invFun i := if i = 10 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIJAKLMNOPQRST" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion624_625 : (subdivide graph624 10 9 18) ≃g graph625 where
  toEquiv := vertices624_625
  map_rel_iff' := by decide +kernel

theorem triangle624_625 :
    (59 : Fin 90) ∈ ring624 ∧ table624.map.edge 59 = 58 ∧
      IsCyclicChain (fun x y => y = table624.map.node x) [58, 57, 60] ∧
      [58, 57, 60].map vertex624 = [9, 18, 10] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks624_625 : ∀ x y : Option (Fin 20),
    lifted marked624 x y ↔ marked625 (insertion624_625 x) (insertion624_625 y) := by
  decide +kernel

def tail624_625 : List (Fin 20) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 11]

theorem lower624_625 : boundary624.reverse.rotate 4 =
    10 :: 9 :: tail624_625 := by decide +kernel

theorem upper624_625 :
    ((BoundaryTriangleRepair.ports (10 : Fin 20) 9 tail624_625).map
      insertion624_625).reverse.rotate 1 = boundary625.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend624_625
    (repair : RepairsContract graph625 marked625 boundary625.reverse) :
    RepairsContract graph624 marked624 boundary624.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower624_625]
  apply descent graph624 marked624 10 9 18 tail624_625
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion624_625
    (lifted marked624) marked625 marks624_625
    _ _ 1 upper624_625 repair


theorem base040 : CfReducible selected040 := by
  change CfReducible cf040
  exact Bulk.Cfg039.reducible 39 (by decide) (by decide)

theorem repair040 : RepairsContract graph040 marked040 boundary040.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base040.coclosure et ((source040 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace040 es).mp hs,ho⟩


theorem base135 : CfReducible selected135 := by
  change CfReducible cf135
  exact Bulk.Cfg134.reducible 134 (by decide) (by decide)

theorem repair135 : RepairsContract graph135 marked135 boundary135.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base135.coclosure et ((source135 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace135 es).mp hs,ho⟩


theorem base218 : CfReducible selected218 := by
  change CfReducible cf218
  exact Bulk.Cfg217.reducible 217 (by decide) (by decide)

theorem repair218 : RepairsContract graph218 marked218 boundary218.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base218.coclosure et ((source218 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace218 es).mp hs,ho⟩


theorem base284 : CfReducible selected284 := by
  change CfReducible cf284
  exact Bulk.Cfg283.reducible 283 (by decide) (by decide)

theorem repair284 : RepairsContract graph284 marked284 boundary284.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base284.coclosure et ((source284 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace284 es).mp hs,ho⟩


theorem base438 : CfReducible selected438 := by
  change CfReducible cf438
  exact Bulk.Cfg437.reducible 437 (by decide) (by decide)

theorem repair438 : RepairsContract graph438 marked438 boundary438.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base438.coclosure et ((source438 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace438 es).mp hs,ho⟩


theorem base625 : CfReducible selected625 := by
  change CfReducible cf625
  exact Bulk.Cfg624.reducible 624 (by decide) (by decide)

theorem repair625 : RepairsContract graph625 marked625 boundary625.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base625.coclosure et ((source625 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace625 es).mp hs,ho⟩


theorem repair097 : RepairsContract graph097 marked097 boundary097.reverse :=
  descend097_218 repair218

theorem reducible097 : CfReducible selected097 := by
  refine ⟨valid097,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair097 et ((source097 et).mp ht) outside closed start
  exact ⟨es,(ringTrace097 es).mpr hs,ho⟩


theorem repair098 : RepairsContract graph098 marked098 boundary098.reverse :=
  descend098_218 repair218

theorem reducible098 : CfReducible selected098 := by
  refine ⟨valid098,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair098 et ((source098 et).mp ht) outside closed start
  exact ⟨es,(ringTrace098 es).mpr hs,ho⟩


theorem repair179 : RepairsContract graph179 marked179 boundary179.reverse :=
  descend179_218 repair218

theorem reducible179 : CfReducible selected179 := by
  refine ⟨valid179,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair179 et ((source179 et).mp ht) outside closed start
  exact ⟨es,(ringTrace179 es).mpr hs,ho⟩


theorem repair029 : RepairsContract graph029 marked029 boundary029.reverse :=
  descend029_040 repair040

theorem reducible029 : CfReducible selected029 := by
  refine ⟨valid029,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair029 et ((source029 et).mp ht) outside closed start
  exact ⟨es,(ringTrace029 es).mpr hs,ho⟩


theorem repair117 : RepairsContract graph117 marked117 boundary117.reverse :=
  descend117_135 repair135

theorem reducible117 : CfReducible selected117 := by
  refine ⟨valid117,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair117 et ((source117 et).mp ht) outside closed start
  exact ⟨es,(ringTrace117 es).mpr hs,ho⟩


theorem repair267 : RepairsContract graph267 marked267 boundary267.reverse :=
  descend267_284 repair284

theorem reducible267 : CfReducible selected267 := by
  refine ⟨valid267,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair267 et ((source267 et).mp ht) outside closed start
  exact ⟨es,(ringTrace267 es).mpr hs,ho⟩


theorem repair406 : RepairsContract graph406 marked406 boundary406.reverse :=
  descend406_438 repair438

theorem reducible406 : CfReducible selected406 := by
  refine ⟨valid406,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair406 et ((source406 et).mp ht) outside closed start
  exact ⟨es,(ringTrace406 es).mpr hs,ho⟩


theorem repair624 : RepairsContract graph624 marked624 boundary624.reverse :=
  descend624_625 repair625

theorem reducible624 : CfReducible selected624 := by
  refine ⟨valid624,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair624 et ((source624 et).mp ht) outside closed start
  exact ⟨es,(ringTrace624 es).mpr hs,ho⟩


end FourColor.TriangleChainARepair
