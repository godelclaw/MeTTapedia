import MettapediaFourColor.TriangleChainGInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Grp13_00
import FourColor.Bulk.Cfg.Grp12_01
import FourColor.Bulk.Cfg.Grp12_03
import FourColor.Bulk.Cfg.Hyb292
import FourColor.Bulk.Cfg.Grp13_09
import FourColor.Bulk.Cfg.Grp13_17

/-!
# Composable repairs by deleting an unselected boundary triangle

Each lower configuration inherits a retained upper repair through the
same boundary-triangle theorem. Complete contracted assignments and the
joint relation of one common exterior survive the transport. No independent
lower colouring certificate is used.
-/

namespace FourColor.TriangleChainGRepair

open Color TriangleChainGInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision
set_option maxRecDepth 32768


def marked020 (x y : Fin 20) : Prop :=
  (x = 0 ∧ y = 13) ∨ (x = 13 ∧ y = 0) ∨
  (x = 2 ∧ y = 13) ∨ (x = 13 ∧ y = 2) ∨
  (x = 4 ∧ y = 14) ∨ (x = 14 ∧ y = 4) ∨
  (x = 6 ∧ y = 14) ∨ (x = 14 ∧ y = 6)
instance (x y) : Decidable (marked020 x y) := by unfold marked020; infer_instance

theorem marks020 : ∀ d : Fin 90,
    marked020 (vertex020 d) (vertex020 (table020.map.edge d)) ↔
      d ∈ table020.map.insertE darts020 := by decide +kernel

theorem source020 (et : List Color) :
    (cfmap selected020).map.CcRingTrace (cfcontract selected020)
      (cfring selected020).reverse et ↔
      ContractTrace graph020 marked020 boundary020.reverse et := by
  rw [contractTrace020]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces020 marked020 darts020
      marks020).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces020 marked020 darts020
      marks020 k,hk⟩


def marked023 (x y : Fin 21) : Prop :=
  (x = 0 ∧ y = 14) ∨ (x = 14 ∧ y = 0) ∨
  (x = 2 ∧ y = 14) ∨ (x = 14 ∧ y = 2) ∨
  (x = 4 ∧ y = 15) ∨ (x = 15 ∧ y = 4) ∨
  (x = 6 ∧ y = 15) ∨ (x = 15 ∧ y = 6)
instance (x y) : Decidable (marked023 x y) := by unfold marked023; infer_instance

theorem marks023 : ∀ d : Fin 94,
    marked023 (vertex023 d) (vertex023 (table023.map.edge d)) ↔
      d ∈ table023.map.insertE darts023 := by decide +kernel

theorem source023 (et : List Color) :
    (cfmap selected023).map.CcRingTrace (cfcontract selected023)
      (cfring selected023).reverse et ↔
      ContractTrace graph023 marked023 boundary023.reverse et := by
  rw [contractTrace023]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces023 marked023 darts023
      marks023).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces023 marked023 darts023
      marks023 k,hk⟩


def marked114 (x y : Fin 19) : Prop :=
  (x = 11 ∧ y = 14) ∨ (x = 14 ∧ y = 11)
instance (x y) : Decidable (marked114 x y) := by unfold marked114; infer_instance

theorem marks114 : ∀ d : Fin 86,
    marked114 (vertex114 d) (vertex114 (table114.map.edge d)) ↔
      d ∈ table114.map.insertE darts114 := by decide +kernel

theorem source114 (et : List Color) :
    (cfmap selected114).map.CcRingTrace (cfcontract selected114)
      (cfring selected114).reverse et ↔
      ContractTrace graph114 marked114 boundary114.reverse et := by
  rw [contractTrace114]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces114 marked114 darts114
      marks114).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces114 marked114 darts114
      marks114 k,hk⟩


def marked129 (x y : Fin 20) : Prop :=
  (x = 12 ∧ y = 15) ∨ (x = 15 ∧ y = 12)
instance (x y) : Decidable (marked129 x y) := by unfold marked129; infer_instance

theorem marks129 : ∀ d : Fin 90,
    marked129 (vertex129 d) (vertex129 (table129.map.edge d)) ↔
      d ∈ table129.map.insertE darts129 := by decide +kernel

theorem source129 (et : List Color) :
    (cfmap selected129).map.CcRingTrace (cfcontract selected129)
      (cfring selected129).reverse et ↔
      ContractTrace graph129 marked129 boundary129.reverse et := by
  rw [contractTrace129]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces129 marked129 darts129
      marks129).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces129 marked129 darts129
      marks129 k,hk⟩


def marked206 (x y : Fin 22) : Prop :=
  (x = 13 ∧ y = 16) ∨ (x = 16 ∧ y = 13)
instance (x y) : Decidable (marked206 x y) := by unfold marked206; infer_instance

theorem marks206 : ∀ d : Fin 100,
    marked206 (vertex206 d) (vertex206 (table206.map.edge d)) ↔
      d ∈ table206.map.insertE darts206 := by decide +kernel

theorem source206 (et : List Color) :
    (cfmap selected206).map.CcRingTrace (cfcontract selected206)
      (cfring selected206).reverse et ↔
      ContractTrace graph206 marked206 boundary206.reverse et := by
  rw [contractTrace206]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces206 marked206 darts206
      marks206).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces206 marked206 darts206
      marks206 k,hk⟩


def marked242 (x y : Fin 19) : Prop :=
  (x = 15 ∧ y = 16) ∨ (x = 16 ∧ y = 15)
instance (x y) : Decidable (marked242 x y) := by unfold marked242; infer_instance

theorem marks242 : ∀ d : Fin 86,
    marked242 (vertex242 d) (vertex242 (table242.map.edge d)) ↔
      d ∈ table242.map.insertE darts242 := by decide +kernel

theorem source242 (et : List Color) :
    (cfmap selected242).map.CcRingTrace (cfcontract selected242)
      (cfring selected242).reverse et ↔
      ContractTrace graph242 marked242 boundary242.reverse et := by
  rw [contractTrace242]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces242 marked242 darts242
      marks242).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces242 marked242 darts242
      marks242 k,hk⟩


def marked251 (x y : Fin 20) : Prop :=
  (x = 16 ∧ y = 17) ∨ (x = 17 ∧ y = 16)
instance (x y) : Decidable (marked251 x y) := by unfold marked251; infer_instance

theorem marks251 : ∀ d : Fin 90,
    marked251 (vertex251 d) (vertex251 (table251.map.edge d)) ↔
      d ∈ table251.map.insertE darts251 := by decide +kernel

theorem source251 (et : List Color) :
    (cfmap selected251).map.CcRingTrace (cfcontract selected251)
      (cfring selected251).reverse et ↔
      ContractTrace graph251 marked251 boundary251.reverse et := by
  rw [contractTrace251]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces251 marked251 darts251
      marks251).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces251 marked251 darts251
      marks251 k,hk⟩


def marked269 (x y : Fin 22) : Prop :=
  (x = 13 ∧ y = 16) ∨ (x = 16 ∧ y = 13)
instance (x y) : Decidable (marked269 x y) := by unfold marked269; infer_instance

theorem marks269 : ∀ d : Fin 100,
    marked269 (vertex269 d) (vertex269 (table269.map.edge d)) ↔
      d ∈ table269.map.insertE darts269 := by decide +kernel

theorem source269 (et : List Color) :
    (cfmap selected269).map.CcRingTrace (cfcontract selected269)
      (cfring selected269).reverse et ↔
      ContractTrace graph269 marked269 boundary269.reverse et := by
  rw [contractTrace269]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces269 marked269 darts269
      marks269).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces269 marked269 darts269
      marks269 k,hk⟩


def marked293 (x y : Fin 23) : Prop :=
  (x = 14 ∧ y = 17) ∨ (x = 17 ∧ y = 14)
instance (x y) : Decidable (marked293 x y) := by unfold marked293; infer_instance

theorem marks293 : ∀ d : Fin 104,
    marked293 (vertex293 d) (vertex293 (table293.map.edge d)) ↔
      d ∈ table293.map.insertE darts293 := by decide +kernel

theorem source293 (et : List Color) :
    (cfmap selected293).map.CcRingTrace (cfcontract selected293)
      (cfring selected293).reverse et ↔
      ContractTrace graph293 marked293 boundary293.reverse et := by
  rw [contractTrace293]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces293 marked293 darts293
      marks293).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces293 marked293 darts293
      marks293 k,hk⟩


def marked407 (x y : Fin 21) : Prop :=
  (x = 12 ∧ y = 18) ∨ (x = 18 ∧ y = 12)
instance (x y) : Decidable (marked407 x y) := by unfold marked407; infer_instance

theorem marks407 : ∀ d : Fin 96,
    marked407 (vertex407 d) (vertex407 (table407.map.edge d)) ↔
      d ∈ table407.map.insertE darts407 := by decide +kernel

theorem source407 (et : List Color) :
    (cfmap selected407).map.CcRingTrace (cfcontract selected407)
      (cfring selected407).reverse et ↔
      ContractTrace graph407 marked407 boundary407.reverse et := by
  rw [contractTrace407]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces407 marked407 darts407
      marks407).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces407 marked407 darts407
      marks407 k,hk⟩


def marked436 (x y : Fin 22) : Prop :=
  (x = 13 ∧ y = 19) ∨ (x = 19 ∧ y = 13)
instance (x y) : Decidable (marked436 x y) := by unfold marked436; infer_instance

theorem marks436 : ∀ d : Fin 100,
    marked436 (vertex436 d) (vertex436 (table436.map.edge d)) ↔
      d ∈ table436.map.insertE darts436 := by decide +kernel

theorem source436 (et : List Color) :
    (cfmap selected436).map.CcRingTrace (cfcontract selected436)
      (cfring selected436).reverse et ↔
      ContractTrace graph436 marked436 boundary436.reverse et := by
  rw [contractTrace436]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces436 marked436 darts436
      marks436).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces436 marked436 darts436
      marks436 k,hk⟩


def marked606 (x y : Fin 21) : Prop :=
  (x = 12 ∧ y = 15) ∨ (x = 15 ∧ y = 12)
instance (x y) : Decidable (marked606 x y) := by unfold marked606; infer_instance

theorem marks606 : ∀ d : Fin 96,
    marked606 (vertex606 d) (vertex606 (table606.map.edge d)) ↔
      d ∈ table606.map.insertE darts606 := by decide +kernel

theorem source606 (et : List Color) :
    (cfmap selected606).map.CcRingTrace (cfcontract selected606)
      (cfring selected606).reverse et ↔
      ContractTrace graph606 marked606 boundary606.reverse et := by
  rw [contractTrace606]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces606 marked606 darts606
      marks606).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces606 marked606 darts606
      marks606 k,hk⟩


def marked617 (x y : Fin 22) : Prop :=
  (x = 13 ∧ y = 16) ∨ (x = 16 ∧ y = 13)
instance (x y) : Decidable (marked617 x y) := by unfold marked617; infer_instance

theorem marks617 : ∀ d : Fin 100,
    marked617 (vertex617 d) (vertex617 (table617.map.edge d)) ↔
      d ∈ table617.map.insertE darts617 := by decide +kernel

theorem source617 (et : List Color) :
    (cfmap selected617).map.CcRingTrace (cfcontract selected617)
      (cfring selected617).reverse et ↔
      ContractTrace graph617 marked617 boundary617.reverse et := by
  rw [contractTrace617]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces617 marked617 darts617
      marks617).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces617 marked617 darts617
      marks617 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def vertices206_293 : Option (Fin 22) ≃ Fin 23 where
  toFun
    | none => 13
    | some i => ConfigurationTable.lookup "ABCDEFGHIJKLMOPQRSTUVW" i
  invFun i := if i = 13 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIJKLMANOPQRSTUV" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion206_293 : (subdivide graph206 12 0 18) ≃g graph293 where
  toEquiv := vertices206_293
  map_rel_iff' := by decide +kernel

theorem triangle206_293 :
    (53 : Fin 100) ∈ ring206 ∧ table206.map.edge 53 = 52 ∧
      IsCyclicChain (fun x y => y = table206.map.node x) [52, 51, 54] ∧
      [52, 51, 54].map vertex206 = [0, 18, 12] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks206_293 : ∀ x y : Option (Fin 22),
    lifted marked206 x y ↔ marked293 (insertion206_293 x) (insertion206_293 y) := by
  decide +kernel

def tail206_293 : List (Fin 22) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

theorem lower206_293 : boundary206.reverse.rotate 11 =
    12 :: 0 :: tail206_293 := by decide +kernel

theorem upper206_293 :
    ((BoundaryTriangleRepair.ports (12 : Fin 22) 0 tail206_293).map
      insertion206_293).reverse.rotate 8 = boundary293.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend206_293
    (repair : RepairsContract graph293 marked293 boundary293.reverse) :
    RepairsContract graph206 marked206 boundary206.reverse := by
  apply rotate_back _ _ _ 11
  rw [lower206_293]
  apply descent graph206 marked206 12 0 18 tail206_293
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion206_293
    (lifted marked206) marked293 marks206_293
    _ _ 8 upper206_293 repair


def vertices269_293 : Option (Fin 22) ≃ Fin 23 where
  toFun
    | none => 9
    | some i => ConfigurationTable.lookup "ABCDEFGHIKLMNOPQRSTUVW" i
  invFun i := if i = 9 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIAJKLMNOPQRSTUV" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion269_293 : (subdivide graph269 9 8 20) ≃g graph293 where
  toEquiv := vertices269_293
  map_rel_iff' := by decide +kernel

theorem triangle269_293 :
    (56 : Fin 100) ∈ ring269 ∧ table269.map.edge 56 = 57 ∧
      IsCyclicChain (fun x y => y = table269.map.node x) [57, 67, 58] ∧
      [57, 67, 58].map vertex269 = [8, 20, 9] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks269_293 : ∀ x y : Option (Fin 22),
    lifted marked269 x y ↔ marked293 (insertion269_293 x) (insertion269_293 y) := by
  decide +kernel

def tail269_293 : List (Fin 22) := [7, 6, 5, 4, 3, 2, 1, 0, 12, 11, 10]

theorem lower269_293 : boundary269.reverse.rotate 7 =
    9 :: 8 :: tail269_293 := by decide +kernel

theorem upper269_293 :
    ((BoundaryTriangleRepair.ports (9 : Fin 22) 8 tail269_293).map
      insertion269_293).rotate 7 = boundary293.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend269_293
    (repair : RepairsContract graph293 marked293 boundary293.reverse) :
    RepairsContract graph269 marked269 boundary269.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower269_293]
  apply descent graph269 marked269 9 8 20 tail269_293
    (by decide +kernel) (by decide +kernel)
  exact transport insertion269_293
    (lifted marked269) marked293 marks269_293
    _ _ 7 upper269_293 repair


def vertices020_023 : Option (Fin 20) ≃ Fin 21 where
  toFun
    | none => 9
    | some i => ConfigurationTable.lookup "ABCDEFGHIKLMNOPQRSTU" i
  invFun i := if i = 9 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIAJKLMNOPQRST" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion020_023 : (subdivide graph020 8 9 18) ≃g graph023 where
  toEquiv := vertices020_023
  map_rel_iff' := by decide +kernel

theorem triangle020_023 :
    (38 : Fin 90) ∈ ring020 ∧ table020.map.edge 38 = 39 ∧
      IsCyclicChain (fun x y => y = table020.map.node x) [39, 47, 40] ∧
      [39, 47, 40].map vertex020 = [9, 18, 8] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks020_023 : ∀ x y : Option (Fin 20),
    lifted marked020 x y ↔ marked023 (insertion020_023 x) (insertion020_023 y) := by
  decide +kernel

def tail020_023 : List (Fin 20) := [10, 11, 0, 1, 2, 3, 4, 5, 6, 7]

theorem lower020_023 : boundary020.reverse.rotate 8 =
    8 :: 9 :: tail020_023 := by decide +kernel

theorem upper020_023 :
    ((BoundaryTriangleRepair.ports (8 : Fin 20) 9 tail020_023).map
      insertion020_023).reverse.rotate 5 = boundary023.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend020_023
    (repair : RepairsContract graph023 marked023 boundary023.reverse) :
    RepairsContract graph020 marked020 boundary020.reverse := by
  apply rotate_back _ _ _ 8
  rw [lower020_023]
  apply descent graph020 marked020 8 9 18 tail020_023
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion020_023
    (lifted marked020) marked023 marks020_023
    _ _ 5 upper020_023 repair


def vertices114_129 : Option (Fin 19) ≃ Fin 20 where
  toFun
    | none => 11
    | some i => ConfigurationTable.lookup "ABCDEFGHIJKMNOPQRST" i
  invFun i := if i = 11 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIJKALMNOPQRS" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion114_129 : (subdivide graph114 10 0 16) ≃g graph129 where
  toEquiv := vertices114_129
  map_rel_iff' := by decide +kernel

theorem triangle114_129 :
    (32 : Fin 86) ∈ ring114 ∧ table114.map.edge 32 = 33 ∧
      IsCyclicChain (fun x y => y = table114.map.node x) [33, 64, 34] ∧
      [33, 64, 34].map vertex114 = [0, 16, 10] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks114_129 : ∀ x y : Option (Fin 19),
    lifted marked114 x y ↔ marked129 (insertion114_129 x) (insertion114_129 y) := by
  decide +kernel

def tail114_129 : List (Fin 19) := [1, 2, 3, 4, 5, 6, 7, 8, 9]

theorem lower114_129 : boundary114.reverse.rotate 6 =
    10 :: 0 :: tail114_129 := by decide +kernel

theorem upper114_129 :
    ((BoundaryTriangleRepair.ports (10 : Fin 19) 0 tail114_129).map
      insertion114_129).rotate 0 = boundary129.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend114_129
    (repair : RepairsContract graph129 marked129 boundary129.reverse) :
    RepairsContract graph114 marked114 boundary114.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower114_129]
  apply descent graph114 marked114 10 0 16 tail114_129
    (by decide +kernel) (by decide +kernel)
  exact transport insertion114_129
    (lifted marked114) marked129 marks114_129
    _ _ 0 upper114_129 repair


def vertices242_251 : Option (Fin 19) ≃ Fin 20 where
  toFun
    | none => 1
    | some i => ConfigurationTable.lookup "ACDEFGHIJKLMNOPQRST" i
  invFun i := if i = 1 then none else
    some (ConfigurationTable.lookup "AABCDEFGHIJKLMNOPQRS" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion242_251 : (subdivide graph242 0 1 13) ≃g graph251 where
  toEquiv := vertices242_251
  map_rel_iff' := by decide +kernel

theorem triangle242_251 :
    (51 : Fin 86) ∈ ring242 ∧ table242.map.edge 51 = 50 ∧
      IsCyclicChain (fun x y => y = table242.map.node x) [50, 49, 52] ∧
      [50, 49, 52].map vertex242 = [1, 13, 0] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks242_251 : ∀ x y : Option (Fin 19),
    lifted marked242 x y ↔ marked251 (insertion242_251 x) (insertion242_251 y) := by
  decide +kernel

def tail242_251 : List (Fin 19) := [2, 3, 4, 5, 6, 7, 8, 9, 10]

theorem lower242_251 : boundary242.reverse.rotate 10 =
    0 :: 1 :: tail242_251 := by decide +kernel

theorem upper242_251 :
    ((BoundaryTriangleRepair.ports (0 : Fin 19) 1 tail242_251).map
      insertion242_251).rotate 0 = boundary251.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend242_251
    (repair : RepairsContract graph251 marked251 boundary251.reverse) :
    RepairsContract graph242 marked242 boundary242.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower242_251]
  apply descent graph242 marked242 0 1 13 tail242_251
    (by decide +kernel) (by decide +kernel)
  exact transport insertion242_251
    (lifted marked242) marked251 marks242_251
    _ _ 0 upper242_251 repair


def vertices407_436 : Option (Fin 21) ≃ Fin 22 where
  toFun
    | none => 8
    | some i => ConfigurationTable.lookup "ABCDEFGHJKLMNOPQRSTUV" i
  invFun i := if i = 8 then none else
    some (ConfigurationTable.lookup "ABCDEFGHAIJKLMNOPQRSTU" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion407_436 : (subdivide graph407 7 8 19) ≃g graph436 where
  toEquiv := vertices407_436
  map_rel_iff' := by decide +kernel

theorem triangle407_436 :
    (71 : Fin 96) ∈ ring407 ∧ table407.map.edge 71 = 70 ∧
      IsCyclicChain (fun x y => y = table407.map.node x) [70, 69, 72] ∧
      [70, 69, 72].map vertex407 = [8, 19, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks407_436 : ∀ x y : Option (Fin 21),
    lifted marked407 x y ↔ marked436 (insertion407_436 x) (insertion407_436 y) := by
  decide +kernel

def tail407_436 : List (Fin 21) := [9, 10, 11, 0, 1, 2, 3, 4, 5, 6]

theorem lower407_436 : boundary407.reverse.rotate 7 =
    7 :: 8 :: tail407_436 := by decide +kernel

theorem upper407_436 :
    ((BoundaryTriangleRepair.ports (7 : Fin 21) 8 tail407_436).map
      insertion407_436).rotate 6 = boundary436.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend407_436
    (repair : RepairsContract graph436 marked436 boundary436.reverse) :
    RepairsContract graph407 marked407 boundary407.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower407_436]
  apply descent graph407 marked407 7 8 19 tail407_436
    (by decide +kernel) (by decide +kernel)
  exact transport insertion407_436
    (lifted marked407) marked436 marks407_436
    _ _ 6 upper407_436 repair


def vertices606_617 : Option (Fin 21) ≃ Fin 22 where
  toFun
    | none => 5
    | some i => ConfigurationTable.lookup "ABCDEGHIJKLMNOPQRSTUV" i
  invFun i := if i = 5 then none else
    some (ConfigurationTable.lookup "ABCDEAFGHIJKLMNOPQRSTU" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion606_617 : (subdivide graph606 5 4 14) ≃g graph617 where
  toEquiv := vertices606_617
  map_rel_iff' := by decide +kernel

theorem triangle606_617 :
    (27 : Fin 96) ∈ ring606 ∧ table606.map.edge 27 = 26 ∧
      IsCyclicChain (fun x y => y = table606.map.node x) [26, 25, 28] ∧
      [26, 25, 28].map vertex606 = [4, 14, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks606_617 : ∀ x y : Option (Fin 21),
    lifted marked606 x y ↔ marked617 (insertion606_617 x) (insertion606_617 y) := by
  decide +kernel

def tail606_617 : List (Fin 21) := [3, 2, 1, 0, 11, 10, 9, 8, 7, 6]

theorem lower606_617 : boundary606.reverse.rotate 9 =
    5 :: 4 :: tail606_617 := by decide +kernel

theorem upper606_617 :
    ((BoundaryTriangleRepair.ports (5 : Fin 21) 4 tail606_617).map
      insertion606_617).rotate 4 = boundary617.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend606_617
    (repair : RepairsContract graph617 marked617 boundary617.reverse) :
    RepairsContract graph606 marked606 boundary606.reverse := by
  apply rotate_back _ _ _ 9
  rw [lower606_617]
  apply descent graph606 marked606 5 4 14 tail606_617
    (by decide +kernel) (by decide +kernel)
  exact transport insertion606_617
    (lifted marked606) marked617 marks606_617
    _ _ 4 upper606_617 repair


theorem base023 : CfReducible selected023 := by
  change CfReducible cf023
  exact Bulk.Cfg022.reducible 22 (by decide) (by decide)

theorem repair023 : RepairsContract graph023 marked023 boundary023.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base023.coclosure et ((source023 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace023 es).mp hs,ho⟩


theorem base129 : CfReducible selected129 := by
  change CfReducible cf129
  exact Bulk.Cfg128.reducible 128 (by decide) (by decide)

theorem repair129 : RepairsContract graph129 marked129 boundary129.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base129.coclosure et ((source129 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace129 es).mp hs,ho⟩


theorem base251 : CfReducible selected251 := by
  change CfReducible cf251
  exact Bulk.Cfg250.reducible 250 (by decide) (by decide)

theorem repair251 : RepairsContract graph251 marked251 boundary251.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base251.coclosure et ((source251 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace251 es).mp hs,ho⟩


theorem base293 : CfReducible selected293 := by
  change CfReducible cf293
  exact Bulk.Hyb292.reducible 292 (by decide) (by decide)

theorem repair293 : RepairsContract graph293 marked293 boundary293.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base293.coclosure et ((source293 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace293 es).mp hs,ho⟩


theorem base436 : CfReducible selected436 := by
  change CfReducible cf436
  exact Bulk.Cfg435.reducible 435 (by decide) (by decide)

theorem repair436 : RepairsContract graph436 marked436 boundary436.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base436.coclosure et ((source436 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace436 es).mp hs,ho⟩


theorem base617 : CfReducible selected617 := by
  change CfReducible cf617
  exact Bulk.Cfg616.reducible 616 (by decide) (by decide)

theorem repair617 : RepairsContract graph617 marked617 boundary617.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base617.coclosure et ((source617 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace617 es).mp hs,ho⟩


theorem repair206 : RepairsContract graph206 marked206 boundary206.reverse :=
  descend206_293 repair293

theorem reducible206 : CfReducible selected206 := by
  refine ⟨valid206,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair206 et ((source206 et).mp ht) outside closed start
  exact ⟨es,(ringTrace206 es).mpr hs,ho⟩


theorem repair269 : RepairsContract graph269 marked269 boundary269.reverse :=
  descend269_293 repair293

theorem reducible269 : CfReducible selected269 := by
  refine ⟨valid269,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair269 et ((source269 et).mp ht) outside closed start
  exact ⟨es,(ringTrace269 es).mpr hs,ho⟩


theorem repair020 : RepairsContract graph020 marked020 boundary020.reverse :=
  descend020_023 repair023

theorem reducible020 : CfReducible selected020 := by
  refine ⟨valid020,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair020 et ((source020 et).mp ht) outside closed start
  exact ⟨es,(ringTrace020 es).mpr hs,ho⟩


theorem repair114 : RepairsContract graph114 marked114 boundary114.reverse :=
  descend114_129 repair129

theorem reducible114 : CfReducible selected114 := by
  refine ⟨valid114,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair114 et ((source114 et).mp ht) outside closed start
  exact ⟨es,(ringTrace114 es).mpr hs,ho⟩


theorem repair242 : RepairsContract graph242 marked242 boundary242.reverse :=
  descend242_251 repair251

theorem reducible242 : CfReducible selected242 := by
  refine ⟨valid242,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair242 et ((source242 et).mp ht) outside closed start
  exact ⟨es,(ringTrace242 es).mpr hs,ho⟩


theorem repair407 : RepairsContract graph407 marked407 boundary407.reverse :=
  descend407_436 repair436

theorem reducible407 : CfReducible selected407 := by
  refine ⟨valid407,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair407 et ((source407 et).mp ht) outside closed start
  exact ⟨es,(ringTrace407 es).mpr hs,ho⟩


theorem repair606 : RepairsContract graph606 marked606 boundary606.reverse :=
  descend606_617 repair617

theorem reducible606 : CfReducible selected606 := by
  refine ⟨valid606,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair606 et ((source606 et).mp ht) outside closed start
  exact ⟨es,(ringTrace606 es).mpr hs,ho⟩


end FourColor.TriangleChainGRepair
