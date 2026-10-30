import MettapediaFourColor.BoundaryTriangleExtensionInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Grp11_00
import FourColor.Bulk.Cfg.Grp10_00
import FourColor.Bulk.Cfg.Grp11_01
import FourColor.Bulk.Cfg.Hyb575
import FourColor.Bulk.Cfg.Hyb625

/-!
# Composable repairs by deleting an unselected boundary triangle

Each lower configuration inherits a retained upper repair through the
same boundary-triangle theorem. Complete contracted assignments and the
joint relation of one common exterior survive the transport. No independent
lower colouring certificate is used.
-/

namespace FourColor.BoundaryTriangleExtensionRepair

open Color BoundaryTriangleExtensionInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision
set_option maxRecDepth 32768


def marked011 (x y : Fin 17) : Prop :=
  (x = 0 ∧ y = 14) ∨ (x = 14 ∧ y = 0) ∨
  (x = 4 ∧ y = 13) ∨ (x = 13 ∧ y = 4) ∨
  (x = 6 ∧ y = 13) ∨ (x = 13 ∧ y = 6) ∨
  (x = 8 ∧ y = 14) ∨ (x = 14 ∧ y = 8)
instance (x y) : Decidable (marked011 x y) := by unfold marked011; infer_instance

theorem marks011 : ∀ d : Fin 76,
    marked011 (vertex011 d) (vertex011 (table011.map.edge d)) ↔
      d ∈ table011.map.insertE darts011 := by decide +kernel

theorem source011 (et : List Color) :
    (cfmap selected011).map.CcRingTrace (cfcontract selected011)
      (cfring selected011).reverse et ↔
      ContractTrace graph011 marked011 boundary011.reverse et := by
  rw [contractTrace011]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces011 marked011 darts011
      marks011).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces011 marked011 darts011
      marks011 k,hk⟩


def marked015 (x y : Fin 18) : Prop :=
  (x = 0 ∧ y = 15) ∨ (x = 15 ∧ y = 0) ∨
  (x = 5 ∧ y = 14) ∨ (x = 14 ∧ y = 5) ∨
  (x = 7 ∧ y = 14) ∨ (x = 14 ∧ y = 7) ∨
  (x = 9 ∧ y = 15) ∨ (x = 15 ∧ y = 9)
instance (x y) : Decidable (marked015 x y) := by unfold marked015; infer_instance

theorem marks015 : ∀ d : Fin 80,
    marked015 (vertex015 d) (vertex015 (table015.map.edge d)) ↔
      d ∈ table015.map.insertE darts015 := by decide +kernel

theorem source015 (et : List Color) :
    (cfmap selected015).map.CcRingTrace (cfcontract selected015)
      (cfring selected015).reverse et ↔
      ContractTrace graph015 marked015 boundary015.reverse et := by
  rw [contractTrace015]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces015 marked015 darts015
      marks015).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces015 marked015 darts015
      marks015 k,hk⟩


def marked027 (x y : Fin 15) : Prop :=
  (x = 9 ∧ y = 13) ∨ (x = 13 ∧ y = 9)
instance (x y) : Decidable (marked027 x y) := by unfold marked027; infer_instance

theorem marks027 : ∀ d : Fin 66,
    marked027 (vertex027 d) (vertex027 (table027.map.edge d)) ↔
      d ∈ table027.map.insertE darts027 := by decide +kernel

theorem source027 (et : List Color) :
    (cfmap selected027).map.CcRingTrace (cfcontract selected027)
      (cfring selected027).reverse et ↔
      ContractTrace graph027 marked027 boundary027.reverse et := by
  rw [contractTrace027]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces027 marked027 darts027
      marks027).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces027 marked027 darts027
      marks027 k,hk⟩


def marked035 (x y : Fin 16) : Prop :=
  (x = 10 ∧ y = 14) ∨ (x = 14 ∧ y = 10)
instance (x y) : Decidable (marked035 x y) := by unfold marked035; infer_instance

theorem marks035 : ∀ d : Fin 70,
    marked035 (vertex035 d) (vertex035 (table035.map.edge d)) ↔
      d ∈ table035.map.insertE darts035 := by decide +kernel

theorem source035 (et : List Color) :
    (cfmap selected035).map.CcRingTrace (cfcontract selected035)
      (cfring selected035).reverse et ↔
      ContractTrace graph035 marked035 boundary035.reverse et := by
  rw [contractTrace035]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces035 marked035 darts035
      marks035).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces035 marked035 darts035
      marks035 k,hk⟩


def marked324 (x y : Fin 15) : Prop :=
  (x = 9 ∧ y = 12) ∨ (x = 12 ∧ y = 9)
instance (x y) : Decidable (marked324 x y) := by unfold marked324; infer_instance

theorem marks324 : ∀ d : Fin 66,
    marked324 (vertex324 d) (vertex324 (table324.map.edge d)) ↔
      d ∈ table324.map.insertE darts324 := by decide +kernel

theorem source324 (et : List Color) :
    (cfmap selected324).map.CcRingTrace (cfcontract selected324)
      (cfring selected324).reverse et ↔
      ContractTrace graph324 marked324 boundary324.reverse et := by
  rw [contractTrace324]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces324 marked324 darts324
      marks324).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces324 marked324 darts324
      marks324 k,hk⟩


def marked327 (x y : Fin 16) : Prop :=
  (x = 10 ∧ y = 13) ∨ (x = 13 ∧ y = 10)
instance (x y) : Decidable (marked327 x y) := by unfold marked327; infer_instance

theorem marks327 : ∀ d : Fin 70,
    marked327 (vertex327 d) (vertex327 (table327.map.edge d)) ↔
      d ∈ table327.map.insertE darts327 := by decide +kernel

theorem source327 (et : List Color) :
    (cfmap selected327).map.CcRingTrace (cfcontract selected327)
      (cfring selected327).reverse et ↔
      ContractTrace graph327 marked327 boundary327.reverse et := by
  rw [contractTrace327]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces327 marked327 darts327
      marks327).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces327 marked327 darts327
      marks327 k,hk⟩


def marked334 (x y : Fin 17) : Prop :=
  (x = 11 ∧ y = 14) ∨ (x = 14 ∧ y = 11)
instance (x y) : Decidable (marked334 x y) := by unfold marked334; infer_instance

theorem marks334 : ∀ d : Fin 74,
    marked334 (vertex334 d) (vertex334 (table334.map.edge d)) ↔
      d ∈ table334.map.insertE darts334 := by decide +kernel

theorem source334 (et : List Color) :
    (cfmap selected334).map.CcRingTrace (cfcontract selected334)
      (cfring selected334).reverse et ↔
      ContractTrace graph334 marked334 boundary334.reverse et := by
  rw [contractTrace334]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces334 marked334 darts334
      marks334).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces334 marked334 darts334
      marks334 k,hk⟩


def marked567 (x y : Fin 17) : Prop :=
  (x = 10 ∧ y = 14) ∨ (x = 14 ∧ y = 10)
instance (x y) : Decidable (marked567 x y) := by unfold marked567; infer_instance

theorem marks567 : ∀ d : Fin 76,
    marked567 (vertex567 d) (vertex567 (table567.map.edge d)) ↔
      d ∈ table567.map.insertE darts567 := by decide +kernel

theorem source567 (et : List Color) :
    (cfmap selected567).map.CcRingTrace (cfcontract selected567)
      (cfring selected567).reverse et ↔
      ContractTrace graph567 marked567 boundary567.reverse et := by
  rw [contractTrace567]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces567 marked567 darts567
      marks567).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces567 marked567 darts567
      marks567 k,hk⟩


def marked570 (x y : Fin 18) : Prop :=
  (x = 11 ∧ y = 14) ∨ (x = 14 ∧ y = 11)
instance (x y) : Decidable (marked570 x y) := by unfold marked570; infer_instance

theorem marks570 : ∀ d : Fin 80,
    marked570 (vertex570 d) (vertex570 (table570.map.edge d)) ↔
      d ∈ table570.map.insertE darts570 := by decide +kernel

theorem source570 (et : List Color) :
    (cfmap selected570).map.CcRingTrace (cfcontract selected570)
      (cfring selected570).reverse et ↔
      ContractTrace graph570 marked570 boundary570.reverse et := by
  rw [contractTrace570]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces570 marked570 darts570
      marks570).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces570 marked570 darts570
      marks570 k,hk⟩


def marked576 (x y : Fin 19) : Prop :=
  (x = 12 ∧ y = 15) ∨ (x = 15 ∧ y = 12)
instance (x y) : Decidable (marked576 x y) := by unfold marked576; infer_instance

theorem marks576 : ∀ d : Fin 84,
    marked576 (vertex576 d) (vertex576 (table576.map.edge d)) ↔
      d ∈ table576.map.insertE darts576 := by decide +kernel

theorem source576 (et : List Color) :
    (cfmap selected576).map.CcRingTrace (cfcontract selected576)
      (cfring selected576).reverse et ↔
      ContractTrace graph576 marked576 boundary576.reverse et := by
  rw [contractTrace576]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces576 marked576 darts576
      marks576).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces576 marked576 darts576
      marks576 k,hk⟩


def marked622 (x y : Fin 19) : Prop :=
  (x = 11 ∧ y = 15) ∨ (x = 15 ∧ y = 11)
instance (x y) : Decidable (marked622 x y) := by unfold marked622; infer_instance

theorem marks622 : ∀ d : Fin 86,
    marked622 (vertex622 d) (vertex622 (table622.map.edge d)) ↔
      d ∈ table622.map.insertE darts622 := by decide +kernel

theorem source622 (et : List Color) :
    (cfmap selected622).map.CcRingTrace (cfcontract selected622)
      (cfring selected622).reverse et ↔
      ContractTrace graph622 marked622 boundary622.reverse et := by
  rw [contractTrace622]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces622 marked622 darts622
      marks622).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces622 marked622 darts622
      marks622 k,hk⟩


def marked623 (x y : Fin 20) : Prop :=
  (x = 12 ∧ y = 16) ∨ (x = 16 ∧ y = 12)
instance (x y) : Decidable (marked623 x y) := by unfold marked623; infer_instance

theorem marks623 : ∀ d : Fin 90,
    marked623 (vertex623 d) (vertex623 (table623.map.edge d)) ↔
      d ∈ table623.map.insertE darts623 := by decide +kernel

theorem source623 (et : List Color) :
    (cfmap selected623).map.CcRingTrace (cfcontract selected623)
      (cfring selected623).reverse et ↔
      ContractTrace graph623 marked623 boundary623.reverse et := by
  rw [contractTrace623]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces623 marked623 darts623
      marks623).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces623 marked623 darts623
      marks623 k,hk⟩


def marked626 (x y : Fin 21) : Prop :=
  (x = 13 ∧ y = 17) ∨ (x = 17 ∧ y = 13)
instance (x y) : Decidable (marked626 x y) := by unfold marked626; infer_instance

theorem marks626 : ∀ d : Fin 94,
    marked626 (vertex626 d) (vertex626 (table626.map.edge d)) ↔
      d ∈ table626.map.insertE darts626 := by decide +kernel

theorem source626 (et : List Color) :
    (cfmap selected626).map.CcRingTrace (cfcontract selected626)
      (cfring selected626).reverse et ↔
      ContractTrace graph626 marked626 boundary626.reverse et := by
  rw [contractTrace626]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces626 marked626 darts626
      marks626).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces626 marked626 darts626
      marks626 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def vertices011_015 : Option (Fin 17) ≃ Fin 18 where
  toFun
    | none => 4
    | some i => ConfigurationTable.lookup "FDCBAKJIHGLNMPOQR" i
  invFun i := if i = 4 then none else
    some (ConfigurationTable.lookup "EDCBAAJIHGFKMLONPQ" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion011_015 : (subdivide graph011 0 1 11) ≃g graph015 where
  toEquiv := vertices011_015
  map_rel_iff' := by decide +kernel

theorem triangle011_015 :
    (37 : Fin 76) ∈ ring011 ∧ table011.map.edge 37 = 36 ∧
      IsCyclicChain (fun x y => y = table011.map.node x) [36, 35, 48] ∧
      [36, 35, 48].map vertex011 = [1, 11, 0] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks011_015 : ∀ x y : Option (Fin 17),
    lifted marked011 x y ↔ marked015 (insertion011_015 x) (insertion011_015 y) := by
  decide +kernel

def tail011_015 : List (Fin 17) := [2, 3, 4, 5, 6, 7, 8, 9]

theorem lower011_015 : boundary011.reverse.rotate 6 =
    0 :: 1 :: tail011_015 := by decide +kernel

theorem upper011_015 :
    ((BoundaryTriangleRepair.ports (0 : Fin 17) 1 tail011_015).map
      insertion011_015).reverse.rotate 6 = boundary015.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend011_015
    (repair : RepairsContract graph015 marked015 boundary015.reverse) :
    RepairsContract graph011 marked011 boundary011.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower011_015]
  apply descent graph011 marked011 0 1 11 tail011_015
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion011_015
    (lifted marked011) marked015 marks011_015
    _ _ 6 upper011_015 repair


def vertices027_035 : Option (Fin 15) ≃ Fin 16 where
  toFun
    | none => 5
    | some i => ConfigurationTable.lookup "ABCDEGHIJKLMNOP" i
  invFun i := if i = 5 then none else
    some (ConfigurationTable.lookup "ABCDEAFGHIJKLMNO" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion027_035 : (subdivide graph027 4 5 11) ≃g graph035 where
  toEquiv := vertices027_035
  map_rel_iff' := by decide +kernel

theorem triangle027_035 :
    (36 : Fin 66) ∈ ring027 ∧ table027.map.edge 36 = 37 ∧
      IsCyclicChain (fun x y => y = table027.map.node x) [37, 51, 38] ∧
      [37, 51, 38].map vertex027 = [5, 11, 4] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks027_035 : ∀ x y : Option (Fin 15),
    lifted marked027 x y ↔ marked035 (insertion027_035 x) (insertion027_035 y) := by
  decide +kernel

def tail027_035 : List (Fin 15) := [6, 7, 8, 0, 1, 2, 3]

theorem lower027_035 : boundary027.reverse.rotate 4 =
    4 :: 5 :: tail027_035 := by decide +kernel

theorem upper027_035 :
    ((BoundaryTriangleRepair.ports (4 : Fin 15) 5 tail027_035).map
      insertion027_035).rotate 6 = boundary035.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend027_035
    (repair : RepairsContract graph035 marked035 boundary035.reverse) :
    RepairsContract graph027 marked027 boundary027.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower027_035]
  apply descent graph027 marked027 4 5 11 tail027_035
    (by decide +kernel) (by decide +kernel)
  exact transport insertion027_035 (lifted marked027) marked035 marks027_035
    _ _ 6 upper027_035 repair


def vertices327_334 : Option (Fin 16) ≃ Fin 17 where
  toFun
    | none => 5
    | some i => ConfigurationTable.lookup "ABCDEGHIJKLMNOPQ" i
  invFun i := if i = 5 then none else
    some (ConfigurationTable.lookup "ABCDEAFGHIJKLMNOP" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion327_334 : (subdivide graph327 5 4 12) ≃g graph334 where
  toEquiv := vertices327_334
  map_rel_iff' := by decide +kernel

theorem triangle327_334 :
    (37 : Fin 70) ∈ ring327 ∧ table327.map.edge 37 = 36 ∧
      IsCyclicChain (fun x y => y = table327.map.node x) [36, 35, 38] ∧
      [36, 35, 38].map vertex327 = [4, 12, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks327_334 : ∀ x y : Option (Fin 16),
    lifted marked327 x y ↔ marked334 (insertion327_334 x) (insertion327_334 y) := by
  decide +kernel

def tail327_334 : List (Fin 16) := [3, 2, 1, 0, 9, 8, 7, 6]

theorem lower327_334 : boundary327.reverse.rotate 7 =
    5 :: 4 :: tail327_334 := by decide +kernel

theorem upper327_334 :
    ((BoundaryTriangleRepair.ports (5 : Fin 16) 4 tail327_334).map
      insertion327_334).reverse.rotate 4 = boundary334.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend327_334
    (repair : RepairsContract graph334 marked334 boundary334.reverse) :
    RepairsContract graph327 marked327 boundary327.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower327_334]
  apply descent graph327 marked327 5 4 12 tail327_334
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion327_334
    (lifted marked327) marked334 marks327_334
    _ _ 4 upper327_334 repair


def vertices570_576 : Option (Fin 18) ≃ Fin 19 where
  toFun
    | none => 5
    | some i => ConfigurationTable.lookup "ABCDEGHIJKLMNOPQRS" i
  invFun i := if i = 5 then none else
    some (ConfigurationTable.lookup "ABCDEAFGHIJKLMNOPQR" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion570_576 : (subdivide graph570 5 4 13) ≃g graph576 where
  toEquiv := vertices570_576
  map_rel_iff' := by decide +kernel

theorem triangle570_576 :
    (37 : Fin 80) ∈ ring570 ∧ table570.map.edge 37 = 36 ∧
      IsCyclicChain (fun x y => y = table570.map.node x) [36, 35, 38] ∧
      [36, 35, 38].map vertex570 = [4, 13, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks570_576 : ∀ x y : Option (Fin 18),
    lifted marked570 x y ↔ marked576 (insertion570_576 x) (insertion570_576 y) := by
  decide +kernel

def tail570_576 : List (Fin 18) := [3, 2, 1, 0, 10, 9, 8, 7, 6]

theorem lower570_576 : boundary570.reverse.rotate 8 =
    5 :: 4 :: tail570_576 := by decide +kernel

theorem upper570_576 :
    ((BoundaryTriangleRepair.ports (5 : Fin 18) 4 tail570_576).map
      insertion570_576).rotate 4 = boundary576.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend570_576
    (repair : RepairsContract graph576 marked576 boundary576.reverse) :
    RepairsContract graph570 marked570 boundary570.reverse := by
  apply rotate_back _ _ _ 8
  rw [lower570_576]
  apply descent graph570 marked570 5 4 13 tail570_576
    (by decide +kernel) (by decide +kernel)
  exact transport insertion570_576 (lifted marked570) marked576 marks570_576
    _ _ 4 upper570_576 repair


def vertices623_626 : Option (Fin 20) ≃ Fin 21 where
  toFun
    | none => 6
    | some i => ConfigurationTable.lookup "ABCDEFHIJKLMNOPQRSTU" i
  invFun i := if i = 6 then none else
    some (ConfigurationTable.lookup "ABCDEFAGHIJKLMNOPQRST" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion623_626 : (subdivide graph623 6 5 15) ≃g graph626 where
  toEquiv := vertices623_626
  map_rel_iff' := by decide +kernel

theorem triangle623_626 :
    (43 : Fin 90) ∈ ring623 ∧ table623.map.edge 43 = 42 ∧
      IsCyclicChain (fun x y => y = table623.map.node x) [42, 41, 44] ∧
      [42, 41, 44].map vertex623 = [5, 15, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks623_626 : ∀ x y : Option (Fin 20),
    lifted marked623 x y ↔ marked626 (insertion623_626 x) (insertion623_626 y) := by
  decide +kernel

def tail623_626 : List (Fin 20) := [4, 3, 2, 1, 0, 11, 10, 9, 8, 7]

theorem lower623_626 : boundary623.reverse.rotate 8 =
    6 :: 5 :: tail623_626 := by decide +kernel

theorem upper623_626 :
    ((BoundaryTriangleRepair.ports (6 : Fin 20) 5 tail623_626).map
      insertion623_626).rotate 5 = boundary626.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend623_626
    (repair : RepairsContract graph626 marked626 boundary626.reverse) :
    RepairsContract graph623 marked623 boundary623.reverse := by
  apply rotate_back _ _ _ 8
  rw [lower623_626]
  apply descent graph623 marked623 6 5 15 tail623_626
    (by decide +kernel) (by decide +kernel)
  exact transport insertion623_626 (lifted marked623) marked626 marks623_626
    _ _ 5 upper623_626 repair


def vertices324_327 : Option (Fin 15) ≃ Fin 16 where
  toFun
    | none => 7
    | some i => ConfigurationTable.lookup "CBAJIGFEDKPONML" i
  invFun i := if i = 7 then none else
    some (ConfigurationTable.lookup "CBAIHGFAEDJONMLK" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion324_327 : (subdivide graph324 4 5 11) ≃g graph327 where
  toEquiv := vertices324_327
  map_rel_iff' := by decide +kernel

theorem triangle324_327 :
    (26 : Fin 66) ∈ ring324 ∧ table324.map.edge 26 = 27 ∧
      IsCyclicChain (fun x y => y = table324.map.node x) [27, 37, 28] ∧
      [27, 37, 28].map vertex324 = [5, 11, 4] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks324_327 : ∀ x y : Option (Fin 15),
    lifted marked324 x y ↔ marked327 (insertion324_327 x) (insertion324_327 y) := by
  decide +kernel

def tail324_327 : List (Fin 15) := [6, 7, 8, 0, 1, 2, 3]

theorem lower324_327 : boundary324.reverse.rotate 4 =
    4 :: 5 :: tail324_327 := by decide +kernel

theorem upper324_327 :
    ((BoundaryTriangleRepair.ports (4 : Fin 15) 5 tail324_327).map
      insertion324_327).rotate 6 = boundary327.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend324_327
    (repair : RepairsContract graph327 marked327 boundary327.reverse) :
    RepairsContract graph324 marked324 boundary324.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower324_327]
  apply descent graph324 marked324 4 5 11 tail324_327
    (by decide +kernel) (by decide +kernel)
  exact transport insertion324_327 (lifted marked324) marked327 marks324_327
    _ _ 6 upper324_327 repair


def vertices567_570 : Option (Fin 17) ≃ Fin 18 where
  toFun
    | none => 8
    | some i => ConfigurationTable.lookup "CBAKJHGFEDLRQPONM" i
  invFun i := if i = 8 then none else
    some (ConfigurationTable.lookup "CBAJIHGFAEDKQPONML" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion567_570 : (subdivide graph567 4 5 12) ≃g graph570 where
  toEquiv := vertices567_570
  map_rel_iff' := by decide +kernel

theorem triangle567_570 :
    (26 : Fin 76) ∈ ring567 ∧ table567.map.edge 26 = 27 ∧
      IsCyclicChain (fun x y => y = table567.map.node x) [27, 37, 28] ∧
      [27, 37, 28].map vertex567 = [5, 12, 4] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks567_570 : ∀ x y : Option (Fin 17),
    lifted marked567 x y ↔ marked570 (insertion567_570 x) (insertion567_570 y) := by
  decide +kernel

def tail567_570 : List (Fin 17) := [6, 7, 8, 9, 0, 1, 2, 3]

theorem lower567_570 : boundary567.reverse.rotate 4 =
    4 :: 5 :: tail567_570 := by decide +kernel

theorem upper567_570 :
    ((BoundaryTriangleRepair.ports (4 : Fin 17) 5 tail567_570).map
      insertion567_570).rotate 7 = boundary570.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend567_570
    (repair : RepairsContract graph570 marked570 boundary570.reverse) :
    RepairsContract graph567 marked567 boundary567.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower567_570]
  apply descent graph567 marked567 4 5 12 tail567_570
    (by decide +kernel) (by decide +kernel)
  exact transport insertion567_570 (lifted marked567) marked570 marks567_570
    _ _ 7 upper567_570 repair


def vertices622_623 : Option (Fin 19) ≃ Fin 20 where
  toFun
    | none => 9
    | some i => ConfigurationTable.lookup "CBALKIHGFEDMTSRQPON" i
  invFun i := if i = 9 then none else
    some (ConfigurationTable.lookup "CBAKJIHGFAEDLSRQPONM" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion622_623 : (subdivide graph622 4 5 13) ≃g graph623 where
  toEquiv := vertices622_623
  map_rel_iff' := by decide +kernel

theorem triangle622_623 :
    (26 : Fin 86) ∈ ring622 ∧ table622.map.edge 26 = 27 ∧
      IsCyclicChain (fun x y => y = table622.map.node x) [27, 37, 28] ∧
      [27, 37, 28].map vertex622 = [5, 13, 4] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks622_623 : ∀ x y : Option (Fin 19),
    lifted marked622 x y ↔ marked623 (insertion622_623 x) (insertion622_623 y) := by
  decide +kernel

def tail622_623 : List (Fin 19) := [6, 7, 8, 9, 10, 0, 1, 2, 3]

theorem lower622_623 : boundary622.reverse.rotate 4 =
    4 :: 5 :: tail622_623 := by decide +kernel

theorem upper622_623 :
    ((BoundaryTriangleRepair.ports (4 : Fin 19) 5 tail622_623).map
      insertion622_623).rotate 8 = boundary623.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend622_623
    (repair : RepairsContract graph623 marked623 boundary623.reverse) :
    RepairsContract graph622 marked622 boundary622.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower622_623]
  apply descent graph622 marked622 4 5 13 tail622_623
    (by decide +kernel) (by decide +kernel)
  exact transport insertion622_623 (lifted marked622) marked623 marks622_623
    _ _ 8 upper622_623 repair


theorem base015 : CfReducible selected015 := by
  change CfReducible cf015
  exact Bulk.Cfg014.reducible 14 (by decide) (by decide)

theorem repair015 : RepairsContract graph015 marked015 boundary015.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base015.coclosure et ((source015 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace015 es).mp hs,ho⟩


theorem base035 : CfReducible selected035 := by
  change CfReducible cf035
  exact Bulk.Cfg034.reducible 34 (by decide) (by decide)

theorem repair035 : RepairsContract graph035 marked035 boundary035.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base035.coclosure et ((source035 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace035 es).mp hs,ho⟩


theorem base334 : CfReducible selected334 := by
  change CfReducible cf334
  exact Bulk.Cfg333.reducible 333 (by decide) (by decide)

theorem repair334 : RepairsContract graph334 marked334 boundary334.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base334.coclosure et ((source334 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace334 es).mp hs,ho⟩


theorem base576 : CfReducible selected576 := by
  change CfReducible cf576
  exact Bulk.Hyb575.reducible 575 (by decide) (by decide)

theorem repair576 : RepairsContract graph576 marked576 boundary576.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base576.coclosure et ((source576 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace576 es).mp hs,ho⟩


theorem base626 : CfReducible selected626 := by
  change CfReducible cf626
  exact Bulk.Hyb625.reducible 625 (by decide) (by decide)

theorem repair626 : RepairsContract graph626 marked626 boundary626.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base626.coclosure et ((source626 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace626 es).mp hs,ho⟩


theorem repair011 : RepairsContract graph011 marked011 boundary011.reverse :=
  descend011_015 repair015

theorem reducible011 : CfReducible selected011 := by
  refine ⟨valid011,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair011 et ((source011 et).mp ht) outside closed start
  exact ⟨es,(ringTrace011 es).mpr hs,ho⟩


theorem repair027 : RepairsContract graph027 marked027 boundary027.reverse :=
  descend027_035 repair035

theorem reducible027 : CfReducible selected027 := by
  refine ⟨valid027,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair027 et ((source027 et).mp ht) outside closed start
  exact ⟨es,(ringTrace027 es).mpr hs,ho⟩


theorem repair327 : RepairsContract graph327 marked327 boundary327.reverse :=
  descend327_334 repair334

theorem reducible327 : CfReducible selected327 := by
  refine ⟨valid327,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair327 et ((source327 et).mp ht) outside closed start
  exact ⟨es,(ringTrace327 es).mpr hs,ho⟩


theorem repair570 : RepairsContract graph570 marked570 boundary570.reverse :=
  descend570_576 repair576

theorem reducible570 : CfReducible selected570 := by
  refine ⟨valid570,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair570 et ((source570 et).mp ht) outside closed start
  exact ⟨es,(ringTrace570 es).mpr hs,ho⟩


theorem repair623 : RepairsContract graph623 marked623 boundary623.reverse :=
  descend623_626 repair626

theorem reducible623 : CfReducible selected623 := by
  refine ⟨valid623,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair623 et ((source623 et).mp ht) outside closed start
  exact ⟨es,(ringTrace623 es).mpr hs,ho⟩


theorem repair324 : RepairsContract graph324 marked324 boundary324.reverse :=
  descend324_327 repair327

theorem reducible324 : CfReducible selected324 := by
  refine ⟨valid324,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair324 et ((source324 et).mp ht) outside closed start
  exact ⟨es,(ringTrace324 es).mpr hs,ho⟩


theorem repair567 : RepairsContract graph567 marked567 boundary567.reverse :=
  descend567_570 repair570

theorem reducible567 : CfReducible selected567 := by
  refine ⟨valid567,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair567 et ((source567 et).mp ht) outside closed start
  exact ⟨es,(ringTrace567 es).mpr hs,ho⟩


theorem repair622 : RepairsContract graph622 marked622 boundary622.reverse :=
  descend622_623 repair623

theorem reducible622 : CfReducible selected622 := by
  refine ⟨valid622,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair622 et ((source622 et).mp ht) outside closed start
  exact ⟨es,(ringTrace622 es).mpr hs,ho⟩


end FourColor.BoundaryTriangleExtensionRepair
