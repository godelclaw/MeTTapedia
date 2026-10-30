import MettapediaFourColor.TriangleChainDInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Grp11_00
import FourColor.Bulk.Cfg.Grp13_01
import FourColor.Bulk.Cfg.Hyb355
import FourColor.Bulk.Cfg.Hyb502
import FourColor.Bulk.Cfg.Hyb574

/-!
# Composable repairs by deleting an unselected boundary triangle

Each lower configuration inherits a retained upper repair through the
same boundary-triangle theorem. Complete contracted assignments and the
joint relation of one common exterior survive the transport. No independent
lower colouring certificate is used.
-/

namespace FourColor.TriangleChainDRepair

open Color TriangleChainDInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision
set_option maxRecDepth 32768


def marked033 (x y : Fin 16) : Prop :=
  (x = 10 ∧ y = 13) ∨ (x = 13 ∧ y = 10)
instance (x y) : Decidable (marked033 x y) := by unfold marked033; infer_instance

theorem marks033 : ∀ d : Fin 70,
    marked033 (vertex033 d) (vertex033 (table033.map.edge d)) ↔
      d ∈ table033.map.insertE darts033 := by decide +kernel

theorem source033 (et : List Color) :
    (cfmap selected033).map.CcRingTrace (cfcontract selected033)
      (cfring selected033).reverse et ↔
      ContractTrace graph033 marked033 boundary033.reverse et := by
  rw [contractTrace033]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces033 marked033 darts033
      marks033).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces033 marked033 darts033
      marks033 k,hk⟩


def marked036 (x y : Fin 16) : Prop :=
  (x = 10 ∧ y = 13) ∨ (x = 13 ∧ y = 10)
instance (x y) : Decidable (marked036 x y) := by unfold marked036; infer_instance

theorem marks036 : ∀ d : Fin 70,
    marked036 (vertex036 d) (vertex036 (table036.map.edge d)) ↔
      d ∈ table036.map.insertE darts036 := by decide +kernel

theorem source036 (et : List Color) :
    (cfmap selected036).map.CcRingTrace (cfcontract selected036)
      (cfring selected036).reverse et ↔
      ContractTrace graph036 marked036 boundary036.reverse et := by
  rw [contractTrace036]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces036 marked036 darts036
      marks036).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces036 marked036 darts036
      marks036 k,hk⟩


def marked047 (x y : Fin 17) : Prop :=
  (x = 11 ∧ y = 14) ∨ (x = 14 ∧ y = 11)
instance (x y) : Decidable (marked047 x y) := by unfold marked047; infer_instance

theorem marks047 : ∀ d : Fin 74,
    marked047 (vertex047 d) (vertex047 (table047.map.edge d)) ↔
      d ∈ table047.map.insertE darts047 := by decide +kernel

theorem source047 (et : List Color) :
    (cfmap selected047).map.CcRingTrace (cfcontract selected047)
      (cfring selected047).reverse et ↔
      ContractTrace graph047 marked047 boundary047.reverse et := by
  rw [contractTrace047]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces047 marked047 darts047
      marks047).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces047 marked047 darts047
      marks047 k,hk⟩


def marked132 (x y : Fin 21) : Prop :=
  (x = 12 ∧ y = 15) ∨ (x = 15 ∧ y = 12)
instance (x y) : Decidable (marked132 x y) := by unfold marked132; infer_instance

theorem marks132 : ∀ d : Fin 96,
    marked132 (vertex132 d) (vertex132 (table132.map.edge d)) ↔
      d ∈ table132.map.insertE darts132 := by decide +kernel

theorem source132 (et : List Color) :
    (cfmap selected132).map.CcRingTrace (cfcontract selected132)
      (cfring selected132).reverse et ↔
      ContractTrace graph132 marked132 boundary132.reverse et := by
  rw [contractTrace132]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces132 marked132 darts132
      marks132).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces132 marked132 darts132
      marks132 k,hk⟩


def marked162 (x y : Fin 22) : Prop :=
  (x = 13 ∧ y = 16) ∨ (x = 16 ∧ y = 13)
instance (x y) : Decidable (marked162 x y) := by unfold marked162; infer_instance

theorem marks162 : ∀ d : Fin 100,
    marked162 (vertex162 d) (vertex162 (table162.map.edge d)) ↔
      d ∈ table162.map.insertE darts162 := by decide +kernel

theorem source162 (et : List Color) :
    (cfmap selected162).map.CcRingTrace (cfcontract selected162)
      (cfring selected162).reverse et ↔
      ContractTrace graph162 marked162 boundary162.reverse et := by
  rw [contractTrace162]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces162 marked162 darts162
      marks162).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces162 marked162 darts162
      marks162 k,hk⟩


def marked341 (x y : Fin 18) : Prop :=
  (x = 11 ∧ y = 15) ∨ (x = 15 ∧ y = 11)
instance (x y) : Decidable (marked341 x y) := by unfold marked341; infer_instance

theorem marks341 : ∀ d : Fin 80,
    marked341 (vertex341 d) (vertex341 (table341.map.edge d)) ↔
      d ∈ table341.map.insertE darts341 := by decide +kernel

theorem source341 (et : List Color) :
    (cfmap selected341).map.CcRingTrace (cfcontract selected341)
      (cfring selected341).reverse et ↔
      ContractTrace graph341 marked341 boundary341.reverse et := by
  rw [contractTrace341]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces341 marked341 darts341
      marks341).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces341 marked341 darts341
      marks341 k,hk⟩


def marked356 (x y : Fin 19) : Prop :=
  (x = 12 ∧ y = 15) ∨ (x = 15 ∧ y = 12)
instance (x y) : Decidable (marked356 x y) := by unfold marked356; infer_instance

theorem marks356 : ∀ d : Fin 84,
    marked356 (vertex356 d) (vertex356 (table356.map.edge d)) ↔
      d ∈ table356.map.insertE darts356 := by decide +kernel

theorem source356 (et : List Color) :
    (cfmap selected356).map.CcRingTrace (cfcontract selected356)
      (cfring selected356).reverse et ↔
      ContractTrace graph356 marked356 boundary356.reverse et := by
  rw [contractTrace356]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces356 marked356 darts356
      marks356).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces356 marked356 darts356
      marks356 k,hk⟩


def marked385 (x y : Fin 22) : Prop :=
  (x = 13 ∧ y = 17) ∨ (x = 17 ∧ y = 13)
instance (x y) : Decidable (marked385 x y) := by unfold marked385; infer_instance

theorem marks385 : ∀ d : Fin 100,
    marked385 (vertex385 d) (vertex385 (table385.map.edge d)) ↔
      d ∈ table385.map.insertE darts385 := by decide +kernel

theorem source385 (et : List Color) :
    (cfmap selected385).map.CcRingTrace (cfcontract selected385)
      (cfring selected385).reverse et ↔
      ContractTrace graph385 marked385 boundary385.reverse et := by
  rw [contractTrace385]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces385 marked385 darts385
      marks385).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces385 marked385 darts385
      marks385 k,hk⟩


def marked476 (x y : Fin 22) : Prop :=
  (x = 13 ∧ y = 17) ∨ (x = 17 ∧ y = 13)
instance (x y) : Decidable (marked476 x y) := by unfold marked476; infer_instance

theorem marks476 : ∀ d : Fin 100,
    marked476 (vertex476 d) (vertex476 (table476.map.edge d)) ↔
      d ∈ table476.map.insertE darts476 := by decide +kernel

theorem source476 (et : List Color) :
    (cfmap selected476).map.CcRingTrace (cfcontract selected476)
      (cfring selected476).reverse et ↔
      ContractTrace graph476 marked476 boundary476.reverse et := by
  rw [contractTrace476]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces476 marked476 darts476
      marks476).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces476 marked476 darts476
      marks476 k,hk⟩


def marked503 (x y : Fin 23) : Prop :=
  (x = 14 ∧ y = 18) ∨ (x = 18 ∧ y = 14)
instance (x y) : Decidable (marked503 x y) := by unfold marked503; infer_instance

theorem marks503 : ∀ d : Fin 104,
    marked503 (vertex503 d) (vertex503 (table503.map.edge d)) ↔
      d ∈ table503.map.insertE darts503 := by decide +kernel

theorem source503 (et : List Color) :
    (cfmap selected503).map.CcRingTrace (cfcontract selected503)
      (cfring selected503).reverse et ↔
      ContractTrace graph503 marked503 boundary503.reverse et := by
  rw [contractTrace503]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces503 marked503 darts503
      marks503).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces503 marked503 darts503
      marks503 k,hk⟩


def marked571 (x y : Fin 18) : Prop :=
  (x = 6 ∧ y = 15) ∨ (x = 15 ∧ y = 6) ∨
  (x = 8 ∧ y = 15) ∨ (x = 15 ∧ y = 8) ∨
  (x = 11 ∧ y = 15) ∨ (x = 15 ∧ y = 11)
instance (x y) : Decidable (marked571 x y) := by unfold marked571; infer_instance

theorem marks571 : ∀ d : Fin 80,
    marked571 (vertex571 d) (vertex571 (table571.map.edge d)) ↔
      d ∈ table571.map.insertE darts571 := by decide +kernel

theorem source571 (et : List Color) :
    (cfmap selected571).map.CcRingTrace (cfcontract selected571)
      (cfring selected571).reverse et ↔
      ContractTrace graph571 marked571 boundary571.reverse et := by
  rw [contractTrace571]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces571 marked571 darts571
      marks571).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces571 marked571 darts571
      marks571 k,hk⟩


def marked575 (x y : Fin 19) : Prop :=
  (x = 6 ∧ y = 16) ∨ (x = 16 ∧ y = 6) ∨
  (x = 8 ∧ y = 16) ∨ (x = 16 ∧ y = 8) ∨
  (x = 12 ∧ y = 16) ∨ (x = 16 ∧ y = 12)
instance (x y) : Decidable (marked575 x y) := by unfold marked575; infer_instance

theorem marks575 : ∀ d : Fin 84,
    marked575 (vertex575 d) (vertex575 (table575.map.edge d)) ↔
      d ∈ table575.map.insertE darts575 := by decide +kernel

theorem source575 (et : List Color) :
    (cfmap selected575).map.CcRingTrace (cfcontract selected575)
      (cfring selected575).reverse et ↔
      ContractTrace graph575 marked575 boundary575.reverse et := by
  rw [contractTrace575]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces575 marked575 darts575
      marks575).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces575 marked575 darts575
      marks575 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def vertices033_047 : Option (Fin 16) ≃ Fin 17 where
  toFun
    | none => 4
    | some i => ConfigurationTable.lookup "ABCDFGHIJKLMNOPQ" i
  invFun i := if i = 4 then none else
    some (ConfigurationTable.lookup "ABCDAEFGHIJKLMNOP" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion033_047 : (subdivide graph033 3 4 12) ≃g graph047 where
  toEquiv := vertices033_047
  map_rel_iff' := by decide +kernel

theorem triangle033_047 :
    (28 : Fin 70) ∈ ring033 ∧ table033.map.edge 28 = 29 ∧
      IsCyclicChain (fun x y => y = table033.map.node x) [29, 37, 30] ∧
      [29, 37, 30].map vertex033 = [4, 12, 3] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks033_047 : ∀ x y : Option (Fin 16),
    lifted marked033 x y ↔ marked047 (insertion033_047 x) (insertion033_047 y) := by
  decide +kernel

def tail033_047 : List (Fin 16) := [5, 6, 7, 8, 9, 0, 1, 2]

theorem lower033_047 : boundary033.reverse.rotate 2 =
    3 :: 4 :: tail033_047 := by decide +kernel

theorem upper033_047 :
    ((BoundaryTriangleRepair.ports (3 : Fin 16) 4 tail033_047).map
      insertion033_047).rotate 9 = boundary047.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend033_047
    (repair : RepairsContract graph047 marked047 boundary047.reverse) :
    RepairsContract graph033 marked033 boundary033.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower033_047]
  apply descent graph033 marked033 3 4 12 tail033_047
    (by decide +kernel) (by decide +kernel)
  exact transport insertion033_047
    (lifted marked033) marked047 marks033_047
    _ _ 9 upper033_047 repair


def vertices036_047 : Option (Fin 16) ≃ Fin 17 where
  toFun
    | none => 6
    | some i => ConfigurationTable.lookup "BAKJIHFEDCLQPONM" i
  invFun i := if i = 6 then none else
    some (ConfigurationTable.lookup "BAJIHGAFEDCKPONML" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion036_047 : (subdivide graph036 5 6 13) ≃g graph047 where
  toEquiv := vertices036_047
  map_rel_iff' := by decide +kernel

theorem triangle036_047 :
    (43 : Fin 70) ∈ ring036 ∧ table036.map.edge 43 = 42 ∧
      IsCyclicChain (fun x y => y = table036.map.node x) [42, 41, 44] ∧
      [42, 41, 44].map vertex036 = [6, 13, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks036_047 : ∀ x y : Option (Fin 16),
    lifted marked036 x y ↔ marked047 (insertion036_047 x) (insertion036_047 y) := by
  decide +kernel

def tail036_047 : List (Fin 16) := [7, 8, 9, 0, 1, 2, 3, 4]

theorem lower036_047 : boundary036.reverse.rotate 7 =
    5 :: 6 :: tail036_047 := by decide +kernel

theorem upper036_047 :
    ((BoundaryTriangleRepair.ports (5 : Fin 16) 6 tail036_047).map
      insertion036_047).reverse.rotate 4 = boundary047.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend036_047
    (repair : RepairsContract graph047 marked047 boundary047.reverse) :
    RepairsContract graph036 marked036 boundary036.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower036_047]
  apply descent graph036 marked036 5 6 13 tail036_047
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion036_047
    (lifted marked036) marked047 marks036_047
    _ _ 4 upper036_047 repair


def vertices385_503 : Option (Fin 22) ≃ Fin 23 where
  toFun
    | none => 13
    | some i => ConfigurationTable.lookup "ABCDEFGHIJKLMOPQRSTUVW" i
  invFun i := if i = 13 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIJKLMANOPQRSTUV" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion385_503 : (subdivide graph385 12 0 19) ≃g graph503 where
  toEquiv := vertices385_503
  map_rel_iff' := by decide +kernel

theorem triangle385_503 :
    (65 : Fin 100) ∈ ring385 ∧ table385.map.edge 65 = 64 ∧
      IsCyclicChain (fun x y => y = table385.map.node x) [64, 63, 66] ∧
      [64, 63, 66].map vertex385 = [0, 19, 12] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks385_503 : ∀ x y : Option (Fin 22),
    lifted marked385 x y ↔ marked503 (insertion385_503 x) (insertion385_503 y) := by
  decide +kernel

def tail385_503 : List (Fin 22) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

theorem lower385_503 : boundary385.reverse.rotate 11 =
    12 :: 0 :: tail385_503 := by decide +kernel

theorem upper385_503 :
    ((BoundaryTriangleRepair.ports (12 : Fin 22) 0 tail385_503).map
      insertion385_503).rotate 3 = boundary503.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend385_503
    (repair : RepairsContract graph503 marked503 boundary503.reverse) :
    RepairsContract graph385 marked385 boundary385.reverse := by
  apply rotate_back _ _ _ 11
  rw [lower385_503]
  apply descent graph385 marked385 12 0 19 tail385_503
    (by decide +kernel) (by decide +kernel)
  exact transport insertion385_503
    (lifted marked385) marked503 marks385_503
    _ _ 3 upper385_503 repair


def vertices476_503 : Option (Fin 22) ≃ Fin 23 where
  toFun
    | none => 9
    | some i => ConfigurationTable.lookup "ABCDEFGHIKLMNOPQRSTUVW" i
  invFun i := if i = 9 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIAJKLMNOPQRSTUV" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion476_503 : (subdivide graph476 8 9 20) ≃g graph503 where
  toEquiv := vertices476_503
  map_rel_iff' := by decide +kernel

theorem triangle476_503 :
    (56 : Fin 100) ∈ ring476 ∧ table476.map.edge 56 = 57 ∧
      IsCyclicChain (fun x y => y = table476.map.node x) [57, 65, 58] ∧
      [57, 65, 58].map vertex476 = [9, 20, 8] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks476_503 : ∀ x y : Option (Fin 22),
    lifted marked476 x y ↔ marked503 (insertion476_503 x) (insertion476_503 y) := by
  decide +kernel

def tail476_503 : List (Fin 22) := [10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7]

theorem lower476_503 : boundary476.reverse.rotate 7 =
    8 :: 9 :: tail476_503 := by decide +kernel

theorem upper476_503 :
    ((BoundaryTriangleRepair.ports (8 : Fin 22) 9 tail476_503).map
      insertion476_503).rotate 7 = boundary503.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend476_503
    (repair : RepairsContract graph503 marked503 boundary503.reverse) :
    RepairsContract graph476 marked476 boundary476.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower476_503]
  apply descent graph476 marked476 8 9 20 tail476_503
    (by decide +kernel) (by decide +kernel)
  exact transport insertion476_503
    (lifted marked476) marked503 marks476_503
    _ _ 7 upper476_503 repair


def vertices132_162 : Option (Fin 21) ≃ Fin 22 where
  toFun
    | none => 9
    | some i => ConfigurationTable.lookup "ABCDEFGHIKLMNOPQRSTUV" i
  invFun i := if i = 9 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIAJKLMNOPQRSTU" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion132_162 : (subdivide graph132 9 8 16) ≃g graph162 where
  toEquiv := vertices132_162
  map_rel_iff' := by decide +kernel

theorem triangle132_162 :
    (44 : Fin 96) ∈ ring132 ∧ table132.map.edge 44 = 45 ∧
      IsCyclicChain (fun x y => y = table132.map.node x) [45, 70, 46] ∧
      [45, 70, 46].map vertex132 = [8, 16, 9] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks132_162 : ∀ x y : Option (Fin 21),
    lifted marked132 x y ↔ marked162 (insertion132_162 x) (insertion132_162 y) := by
  decide +kernel

def tail132_162 : List (Fin 21) := [7, 6, 5, 4, 3, 2, 1, 0, 11, 10]

theorem lower132_162 : boundary132.reverse.rotate 5 =
    9 :: 8 :: tail132_162 := by decide +kernel

theorem upper132_162 :
    ((BoundaryTriangleRepair.ports (9 : Fin 21) 8 tail132_162).map
      insertion132_162).rotate 8 = boundary162.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend132_162
    (repair : RepairsContract graph162 marked162 boundary162.reverse) :
    RepairsContract graph132 marked132 boundary132.reverse := by
  apply rotate_back _ _ _ 5
  rw [lower132_162]
  apply descent graph132 marked132 9 8 16 tail132_162
    (by decide +kernel) (by decide +kernel)
  exact transport insertion132_162
    (lifted marked132) marked162 marks132_162
    _ _ 8 upper132_162 repair


def vertices341_356 : Option (Fin 18) ≃ Fin 19 where
  toFun
    | none => 7
    | some i => ConfigurationTable.lookup "BALKJIGFEDCMSRQPON" i
  invFun i := if i = 7 then none else
    some (ConfigurationTable.lookup "BAKJIHGAFEDCLRQPONM" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion341_356 : (subdivide graph341 5 6 14) ≃g graph356 where
  toEquiv := vertices341_356
  map_rel_iff' := by decide +kernel

theorem triangle341_356 :
    (49 : Fin 80) ∈ ring341 ∧ table341.map.edge 49 = 48 ∧
      IsCyclicChain (fun x y => y = table341.map.node x) [48, 47, 50] ∧
      [48, 47, 50].map vertex341 = [6, 14, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks341_356 : ∀ x y : Option (Fin 18),
    lifted marked341 x y ↔ marked356 (insertion341_356 x) (insertion341_356 y) := by
  decide +kernel

def tail341_356 : List (Fin 18) := [7, 8, 9, 10, 0, 1, 2, 3, 4]

theorem lower341_356 : boundary341.reverse.rotate 7 =
    5 :: 6 :: tail341_356 := by decide +kernel

theorem upper341_356 :
    ((BoundaryTriangleRepair.ports (5 : Fin 18) 6 tail341_356).map
      insertion341_356).reverse.rotate 4 = boundary356.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend341_356
    (repair : RepairsContract graph356 marked356 boundary356.reverse) :
    RepairsContract graph341 marked341 boundary341.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower341_356]
  apply descent graph341 marked341 5 6 14 tail341_356
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion341_356
    (lifted marked341) marked356 marks341_356
    _ _ 4 upper341_356 repair


def vertices571_575 : Option (Fin 18) ≃ Fin 19 where
  toFun
    | none => 9
    | some i => ConfigurationTable.lookup "ABCDEFGHIKLMNOPQRS" i
  invFun i := if i = 9 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIAJKLMNOPQR" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion571_575 : (subdivide graph571 9 8 16) ≃g graph575 where
  toEquiv := vertices571_575
  map_rel_iff' := by decide +kernel

theorem triangle571_575 :
    (53 : Fin 80) ∈ ring571 ∧ table571.map.edge 53 = 52 ∧
      IsCyclicChain (fun x y => y = table571.map.node x) [52, 51, 54] ∧
      [52, 51, 54].map vertex571 = [8, 16, 9] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks571_575 : ∀ x y : Option (Fin 18),
    lifted marked571 x y ↔ marked575 (insertion571_575 x) (insertion571_575 y) := by
  decide +kernel

def tail571_575 : List (Fin 18) := [7, 6, 5, 4, 3, 2, 1, 0, 10]

theorem lower571_575 : boundary571.reverse.rotate 4 =
    9 :: 8 :: tail571_575 := by decide +kernel

theorem upper571_575 :
    ((BoundaryTriangleRepair.ports (9 : Fin 18) 8 tail571_575).map
      insertion571_575).reverse.rotate 1 = boundary575.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend571_575
    (repair : RepairsContract graph575 marked575 boundary575.reverse) :
    RepairsContract graph571 marked571 boundary571.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower571_575]
  apply descent graph571 marked571 9 8 16 tail571_575
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion571_575
    (lifted marked571) marked575 marks571_575
    _ _ 1 upper571_575 repair


theorem base047 : CfReducible selected047 := by
  change CfReducible cf047
  exact Bulk.Cfg046.reducible 46 (by decide) (by decide)

theorem repair047 : RepairsContract graph047 marked047 boundary047.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base047.coclosure et ((source047 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace047 es).mp hs,ho⟩


theorem base162 : CfReducible selected162 := by
  change CfReducible cf162
  exact Bulk.Cfg161.reducible 161 (by decide) (by decide)

theorem repair162 : RepairsContract graph162 marked162 boundary162.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base162.coclosure et ((source162 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace162 es).mp hs,ho⟩


theorem base356 : CfReducible selected356 := by
  change CfReducible cf356
  exact Bulk.Hyb355.reducible 355 (by decide) (by decide)

theorem repair356 : RepairsContract graph356 marked356 boundary356.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base356.coclosure et ((source356 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace356 es).mp hs,ho⟩


theorem base503 : CfReducible selected503 := by
  change CfReducible cf503
  exact Bulk.Hyb502.reducible 502 (by decide) (by decide)

theorem repair503 : RepairsContract graph503 marked503 boundary503.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base503.coclosure et ((source503 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace503 es).mp hs,ho⟩


theorem base575 : CfReducible selected575 := by
  change CfReducible cf575
  exact Bulk.Hyb574.reducible 574 (by decide) (by decide)

theorem repair575 : RepairsContract graph575 marked575 boundary575.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base575.coclosure et ((source575 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace575 es).mp hs,ho⟩


theorem repair033 : RepairsContract graph033 marked033 boundary033.reverse :=
  descend033_047 repair047

theorem reducible033 : CfReducible selected033 := by
  refine ⟨valid033,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair033 et ((source033 et).mp ht) outside closed start
  exact ⟨es,(ringTrace033 es).mpr hs,ho⟩


theorem repair036 : RepairsContract graph036 marked036 boundary036.reverse :=
  descend036_047 repair047

theorem reducible036 : CfReducible selected036 := by
  refine ⟨valid036,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair036 et ((source036 et).mp ht) outside closed start
  exact ⟨es,(ringTrace036 es).mpr hs,ho⟩


theorem repair385 : RepairsContract graph385 marked385 boundary385.reverse :=
  descend385_503 repair503

theorem reducible385 : CfReducible selected385 := by
  refine ⟨valid385,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair385 et ((source385 et).mp ht) outside closed start
  exact ⟨es,(ringTrace385 es).mpr hs,ho⟩


theorem repair476 : RepairsContract graph476 marked476 boundary476.reverse :=
  descend476_503 repair503

theorem reducible476 : CfReducible selected476 := by
  refine ⟨valid476,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair476 et ((source476 et).mp ht) outside closed start
  exact ⟨es,(ringTrace476 es).mpr hs,ho⟩


theorem repair132 : RepairsContract graph132 marked132 boundary132.reverse :=
  descend132_162 repair162

theorem reducible132 : CfReducible selected132 := by
  refine ⟨valid132,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair132 et ((source132 et).mp ht) outside closed start
  exact ⟨es,(ringTrace132 es).mpr hs,ho⟩


theorem repair341 : RepairsContract graph341 marked341 boundary341.reverse :=
  descend341_356 repair356

theorem reducible341 : CfReducible selected341 := by
  refine ⟨valid341,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair341 et ((source341 et).mp ht) outside closed start
  exact ⟨es,(ringTrace341 es).mpr hs,ho⟩


theorem repair571 : RepairsContract graph571 marked571 boundary571.reverse :=
  descend571_575 repair575

theorem reducible571 : CfReducible selected571 := by
  refine ⟨valid571,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair571 et ((source571 et).mp ht) outside closed start
  exact ⟨es,(ringTrace571 es).mpr hs,ho⟩


end FourColor.TriangleChainDRepair
