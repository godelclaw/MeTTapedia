import MettapediaFourColor.TriangleChainBInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Grp11_00
import FourColor.Bulk.Cfg.Grp11_01
import FourColor.Bulk.Cfg.Hyb285
import FourColor.Bulk.Cfg.Grp12_04
import FourColor.Bulk.Cfg.Grp13_10
import FourColor.Bulk.Cfg.Hyb629

/-!
# Composable repairs by deleting an unselected boundary triangle

Each lower configuration inherits a retained upper repair through the
same boundary-triangle theorem. Complete contracted assignments and the
joint relation of one common exterior survive the transport. No independent
lower colouring certificate is used.
-/

namespace FourColor.TriangleChainBRepair

open Color TriangleChainBInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision
set_option maxRecDepth 32768


def marked030 (x y : Fin 18) : Prop :=
  (x = 10 ∧ y = 14) ∨ (x = 14 ∧ y = 10)
instance (x y) : Decidable (marked030 x y) := by unfold marked030; infer_instance

theorem marks030 : ∀ d : Fin 82,
    marked030 (vertex030 d) (vertex030 (table030.map.edge d)) ↔
      d ∈ table030.map.insertE darts030 := by decide +kernel

theorem source030 (et : List Color) :
    (cfmap selected030).map.CcRingTrace (cfcontract selected030)
      (cfring selected030).reverse et ↔
      ContractTrace graph030 marked030 boundary030.reverse et := by
  rw [contractTrace030]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces030 marked030 darts030
      marks030).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces030 marked030 darts030
      marks030 k,hk⟩


def marked042 (x y : Fin 19) : Prop :=
  (x = 11 ∧ y = 15) ∨ (x = 15 ∧ y = 11)
instance (x y) : Decidable (marked042 x y) := by unfold marked042; infer_instance

theorem marks042 : ∀ d : Fin 86,
    marked042 (vertex042 d) (vertex042 (table042.map.edge d)) ↔
      d ∈ table042.map.insertE darts042 := by decide +kernel

theorem source042 (et : List Color) :
    (cfmap selected042).map.CcRingTrace (cfcontract selected042)
      (cfring selected042).reverse et ↔
      ContractTrace graph042 marked042 boundary042.reverse et := by
  rw [contractTrace042]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces042 marked042 darts042
      marks042).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces042 marked042 darts042
      marks042 k,hk⟩


def marked048 (x y : Fin 17) : Prop :=
  (x = 13 ∧ y = 14) ∨ (x = 14 ∧ y = 13)
instance (x y) : Decidable (marked048 x y) := by unfold marked048; infer_instance

theorem marks048 : ∀ d : Fin 76,
    marked048 (vertex048 d) (vertex048 (table048.map.edge d)) ↔
      d ∈ table048.map.insertE darts048 := by decide +kernel

theorem source048 (et : List Color) :
    (cfmap selected048).map.CcRingTrace (cfcontract selected048)
      (cfring selected048).reverse et ↔
      ContractTrace graph048 marked048 boundary048.reverse et := by
  rw [contractTrace048]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces048 marked048 darts048
      marks048).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces048 marked048 darts048
      marks048 k,hk⟩


def marked136 (x y : Fin 18) : Prop :=
  (x = 14 ∧ y = 15) ∨ (x = 15 ∧ y = 14)
instance (x y) : Decidable (marked136 x y) := by unfold marked136; infer_instance

theorem marks136 : ∀ d : Fin 80,
    marked136 (vertex136 d) (vertex136 (table136.map.edge d)) ↔
      d ∈ table136.map.insertE darts136 := by decide +kernel

theorem source136 (et : List Color) :
    (cfmap selected136).map.CcRingTrace (cfcontract selected136)
      (cfring selected136).reverse et ↔
      ContractTrace graph136 marked136 boundary136.reverse et := by
  rw [contractTrace136]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces136 marked136 darts136
      marks136).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces136 marked136 darts136
      marks136 k,hk⟩


def marked268 (x y : Fin 22) : Prop :=
  (x = 13 ∧ y = 18) ∨ (x = 18 ∧ y = 13)
instance (x y) : Decidable (marked268 x y) := by unfold marked268; infer_instance

theorem marks268 : ∀ d : Fin 100,
    marked268 (vertex268 d) (vertex268 (table268.map.edge d)) ↔
      d ∈ table268.map.insertE darts268 := by decide +kernel

theorem source268 (et : List Color) :
    (cfmap selected268).map.CcRingTrace (cfcontract selected268)
      (cfring selected268).reverse et ↔
      ContractTrace graph268 marked268 boundary268.reverse et := by
  rw [contractTrace268]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces268 marked268 darts268
      marks268).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces268 marked268 darts268
      marks268 k,hk⟩


def marked286 (x y : Fin 23) : Prop :=
  (x = 14 ∧ y = 19) ∨ (x = 19 ∧ y = 14)
instance (x y) : Decidable (marked286 x y) := by unfold marked286; infer_instance

theorem marks286 : ∀ d : Fin 104,
    marked286 (vertex286 d) (vertex286 (table286.map.edge d)) ↔
      d ∈ table286.map.insertE darts286 := by decide +kernel

theorem source286 (et : List Color) :
    (cfmap selected286).map.CcRingTrace (cfcontract selected286)
      (cfring selected286).reverse et ↔
      ContractTrace graph286 marked286 boundary286.reverse et := by
  rw [contractTrace286]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces286 marked286 darts286
      marks286).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces286 marked286 darts286
      marks286 k,hk⟩


def marked326 (x y : Fin 18) : Prop :=
  (x = 10 ∧ y = 13) ∨ (x = 13 ∧ y = 10)
instance (x y) : Decidable (marked326 x y) := by unfold marked326; infer_instance

theorem marks326 : ∀ d : Fin 82,
    marked326 (vertex326 d) (vertex326 (table326.map.edge d)) ↔
      d ∈ table326.map.insertE darts326 := by decide +kernel

theorem source326 (et : List Color) :
    (cfmap selected326).map.CcRingTrace (cfcontract selected326)
      (cfring selected326).reverse et ↔
      ContractTrace graph326 marked326 boundary326.reverse et := by
  rw [contractTrace326]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces326 marked326 darts326
      marks326).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces326 marked326 darts326
      marks326 k,hk⟩


def marked331 (x y : Fin 19) : Prop :=
  (x = 11 ∧ y = 14) ∨ (x = 14 ∧ y = 11)
instance (x y) : Decidable (marked331 x y) := by unfold marked331; infer_instance

theorem marks331 : ∀ d : Fin 86,
    marked331 (vertex331 d) (vertex331 (table331.map.edge d)) ↔
      d ∈ table331.map.insertE darts331 := by decide +kernel

theorem source331 (et : List Color) :
    (cfmap selected331).map.CcRingTrace (cfcontract selected331)
      (cfring selected331).reverse et ↔
      ContractTrace graph331 marked331 boundary331.reverse et := by
  rw [contractTrace331]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces331 marked331 darts331
      marks331).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces331 marked331 darts331
      marks331 k,hk⟩


def marked332 (x y : Fin 19) : Prop :=
  (x = 11 ∧ y = 13) ∨ (x = 13 ∧ y = 11)
instance (x y) : Decidable (marked332 x y) := by unfold marked332; infer_instance

theorem marks332 : ∀ d : Fin 86,
    marked332 (vertex332 d) (vertex332 (table332.map.edge d)) ↔
      d ∈ table332.map.insertE darts332 := by decide +kernel

theorem source332 (et : List Color) :
    (cfmap selected332).map.CcRingTrace (cfcontract selected332)
      (cfring selected332).reverse et ↔
      ContractTrace graph332 marked332 boundary332.reverse et := by
  rw [contractTrace332]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces332 marked332 darts332
      marks332).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces332 marked332 darts332
      marks332 k,hk⟩


def marked345 (x y : Fin 20) : Prop :=
  (x = 12 ∧ y = 14) ∨ (x = 14 ∧ y = 12)
instance (x y) : Decidable (marked345 x y) := by unfold marked345; infer_instance

theorem marks345 : ∀ d : Fin 90,
    marked345 (vertex345 d) (vertex345 (table345.map.edge d)) ↔
      d ∈ table345.map.insertE darts345 := by decide +kernel

theorem source345 (et : List Color) :
    (cfmap selected345).map.CcRingTrace (cfcontract selected345)
      (cfring selected345).reverse et ↔
      ContractTrace graph345 marked345 boundary345.reverse et := by
  rw [contractTrace345]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces345 marked345 darts345
      marks345).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces345 marked345 darts345
      marks345 k,hk⟩


def marked409 (x y : Fin 22) : Prop :=
  (x = 12 ∧ y = 16) ∨ (x = 16 ∧ y = 12)
instance (x y) : Decidable (marked409 x y) := by unfold marked409; infer_instance

theorem marks409 : ∀ d : Fin 102,
    marked409 (vertex409 d) (vertex409 (table409.map.edge d)) ↔
      d ∈ table409.map.insertE darts409 := by decide +kernel

theorem source409 (et : List Color) :
    (cfmap selected409).map.CcRingTrace (cfcontract selected409)
      (cfring selected409).reverse et ↔
      ContractTrace graph409 marked409 boundary409.reverse et := by
  rw [contractTrace409]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces409 marked409 darts409
      marks409).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces409 marked409 darts409
      marks409 k,hk⟩


def marked441 (x y : Fin 23) : Prop :=
  (x = 13 ∧ y = 17) ∨ (x = 17 ∧ y = 13)
instance (x y) : Decidable (marked441 x y) := by unfold marked441; infer_instance

theorem marks441 : ∀ d : Fin 106,
    marked441 (vertex441 d) (vertex441 (table441.map.edge d)) ↔
      d ∈ table441.map.insertE darts441 := by decide +kernel

theorem source441 (et : List Color) :
    (cfmap selected441).map.CcRingTrace (cfcontract selected441)
      (cfring selected441).reverse et ↔
      ContractTrace graph441 marked441 boundary441.reverse et := by
  rw [contractTrace441]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces441 marked441 darts441
      marks441).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces441 marked441 darts441
      marks441 k,hk⟩


def marked629 (x y : Fin 22) : Prop :=
  (x = 18 ∧ y = 19) ∨ (x = 19 ∧ y = 18)
instance (x y) : Decidable (marked629 x y) := by unfold marked629; infer_instance

theorem marks629 : ∀ d : Fin 100,
    marked629 (vertex629 d) (vertex629 (table629.map.edge d)) ↔
      d ∈ table629.map.insertE darts629 := by decide +kernel

theorem source629 (et : List Color) :
    (cfmap selected629).map.CcRingTrace (cfcontract selected629)
      (cfring selected629).reverse et ↔
      ContractTrace graph629 marked629 boundary629.reverse et := by
  rw [contractTrace629]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces629 marked629 darts629
      marks629).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces629 marked629 darts629
      marks629 k,hk⟩


def marked630 (x y : Fin 23) : Prop :=
  (x = 19 ∧ y = 20) ∨ (x = 20 ∧ y = 19)
instance (x y) : Decidable (marked630 x y) := by unfold marked630; infer_instance

theorem marks630 : ∀ d : Fin 104,
    marked630 (vertex630 d) (vertex630 (table630.map.edge d)) ↔
      d ∈ table630.map.insertE darts630 := by decide +kernel

theorem source630 (et : List Color) :
    (cfmap selected630).map.CcRingTrace (cfcontract selected630)
      (cfring selected630).reverse et ↔
      ContractTrace graph630 marked630 boundary630.reverse et := by
  rw [contractTrace630]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces630 marked630 darts630
      marks630).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces630 marked630 darts630
      marks630 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def vertices332_345 : Option (Fin 19) ≃ Fin 20 where
  toFun
    | none => 8
    | some i => ConfigurationTable.lookup "ABCDEFGHJKLMNOPQRST" i
  invFun i := if i = 8 then none else
    some (ConfigurationTable.lookup "ABCDEFGHAIJKLMNOPQRS" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion332_345 : (subdivide graph332 8 7 16) ≃g graph345 where
  toEquiv := vertices332_345
  map_rel_iff' := by decide +kernel

theorem triangle332_345 :
    (44 : Fin 86) ∈ ring332 ∧ table332.map.edge 44 = 45 ∧
      IsCyclicChain (fun x y => y = table332.map.node x) [45, 59, 46] ∧
      [45, 59, 46].map vertex332 = [7, 16, 8] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks332_345 : ∀ x y : Option (Fin 19),
    lifted marked332 x y ↔ marked345 (insertion332_345 x) (insertion332_345 y) := by
  decide +kernel

def tail332_345 : List (Fin 19) := [6, 5, 4, 3, 2, 1, 0, 10, 9]

theorem lower332_345 : boundary332.reverse.rotate 10 =
    8 :: 7 :: tail332_345 := by decide +kernel

theorem upper332_345 :
    ((BoundaryTriangleRepair.ports (8 : Fin 19) 7 tail332_345).map
      insertion332_345).rotate 10 = boundary345.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend332_345
    (repair : RepairsContract graph345 marked345 boundary345.reverse) :
    RepairsContract graph332 marked332 boundary332.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower332_345]
  apply descent graph332 marked332 8 7 16 tail332_345
    (by decide +kernel) (by decide +kernel)
  exact transport insertion332_345
    (lifted marked332) marked345 marks332_345
    _ _ 10 upper332_345 repair


def vertices326_332 : Option (Fin 18) ≃ Fin 19 where
  toFun
    | none => 4
    | some i => ConfigurationTable.lookup "HGFDCBAKJILPONMRQS" i
  invFun i := if i = 4 then none else
    some (ConfigurationTable.lookup "GFEDACBAJIHKONMLQPR" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion326_332 : (subdivide graph326 2 3 12) ≃g graph332 where
  toEquiv := vertices326_332
  map_rel_iff' := by decide +kernel

theorem triangle326_332 :
    (23 : Fin 82) ∈ ring326 ∧ table326.map.edge 23 = 22 ∧
      IsCyclicChain (fun x y => y = table326.map.node x) [22, 21, 24] ∧
      [22, 21, 24].map vertex326 = [3, 12, 2] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks326_332 : ∀ x y : Option (Fin 18),
    lifted marked326 x y ↔ marked332 (insertion326_332 x) (insertion326_332 y) := by
  decide +kernel

def tail326_332 : List (Fin 18) := [4, 5, 6, 7, 8, 9, 0, 1]

theorem lower326_332 : boundary326.reverse.rotate 8 =
    2 :: 3 :: tail326_332 := by decide +kernel

theorem upper326_332 :
    ((BoundaryTriangleRepair.ports (2 : Fin 18) 3 tail326_332).map
      insertion326_332).rotate 9 = boundary332.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend326_332
    (repair : RepairsContract graph332 marked332 boundary332.reverse) :
    RepairsContract graph326 marked326 boundary326.reverse := by
  apply rotate_back _ _ _ 8
  rw [lower326_332]
  apply descent graph326 marked326 2 3 12 tail326_332
    (by decide +kernel) (by decide +kernel)
  exact transport insertion326_332
    (lifted marked326) marked332 marks326_332
    _ _ 9 upper326_332 repair


def vertices331_345 : Option (Fin 19) ≃ Fin 20 where
  toFun
    | none => 4
    | some i => ConfigurationTable.lookup "HGFDCBALKJIMQPONSRT" i
  invFun i := if i = 4 then none else
    some (ConfigurationTable.lookup "GFEDACBAKJIHLPONMRQS" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion331_345 : (subdivide graph331 2 3 13) ≃g graph345 where
  toEquiv := vertices331_345
  map_rel_iff' := by decide +kernel

theorem triangle331_345 :
    (39 : Fin 86) ∈ ring331 ∧ table331.map.edge 39 = 38 ∧
      IsCyclicChain (fun x y => y = table331.map.node x) [38, 37, 40] ∧
      [38, 37, 40].map vertex331 = [3, 13, 2] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks331_345 : ∀ x y : Option (Fin 19),
    lifted marked331 x y ↔ marked345 (insertion331_345 x) (insertion331_345 y) := by
  decide +kernel

def tail331_345 : List (Fin 19) := [4, 5, 6, 7, 8, 9, 10, 0, 1]

theorem lower331_345 : boundary331.reverse.rotate 4 =
    2 :: 3 :: tail331_345 := by decide +kernel

theorem upper331_345 :
    ((BoundaryTriangleRepair.ports (2 : Fin 19) 3 tail331_345).map
      insertion331_345).rotate 6 = boundary345.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend331_345
    (repair : RepairsContract graph345 marked345 boundary345.reverse) :
    RepairsContract graph331 marked331 boundary331.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower331_345]
  apply descent graph331 marked331 2 3 13 tail331_345
    (by decide +kernel) (by decide +kernel)
  exact transport insertion331_345
    (lifted marked331) marked345 marks331_345
    _ _ 6 upper331_345 repair


def vertices030_042 : Option (Fin 18) ≃ Fin 19 where
  toFun
    | none => 6
    | some i => ConfigurationTable.lookup "ABCDEFHIJKLMNOPQRS" i
  invFun i := if i = 6 then none else
    some (ConfigurationTable.lookup "ABCDEFAGHIJKLMNOPQR" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion030_042 : (subdivide graph030 6 5 16) ≃g graph042 where
  toEquiv := vertices030_042
  map_rel_iff' := by decide +kernel

theorem triangle030_042 :
    (52 : Fin 82) ∈ ring030 ∧ table030.map.edge 52 = 53 ∧
      IsCyclicChain (fun x y => y = table030.map.node x) [53, 63, 54] ∧
      [53, 63, 54].map vertex030 = [5, 16, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks030_042 : ∀ x y : Option (Fin 18),
    lifted marked030 x y ↔ marked042 (insertion030_042 x) (insertion030_042 y) := by
  decide +kernel

def tail030_042 : List (Fin 18) := [4, 3, 2, 1, 0, 9, 8, 7]

theorem lower030_042 : boundary030.reverse.rotate 2 =
    6 :: 5 :: tail030_042 := by decide +kernel

theorem upper030_042 :
    ((BoundaryTriangleRepair.ports (6 : Fin 18) 5 tail030_042).map
      insertion030_042).rotate 0 = boundary042.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend030_042
    (repair : RepairsContract graph042 marked042 boundary042.reverse) :
    RepairsContract graph030 marked030 boundary030.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower030_042]
  apply descent graph030 marked030 6 5 16 tail030_042
    (by decide +kernel) (by decide +kernel)
  exact transport insertion030_042
    (lifted marked030) marked042 marks030_042
    _ _ 0 upper030_042 repair


def vertices048_136 : Option (Fin 17) ≃ Fin 18 where
  toFun
    | none => 10
    | some i => ConfigurationTable.lookup "ABCDEFGHIJLMNOPQR" i
  invFun i := if i = 10 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIJAKLMNOPQ" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion048_136 : (subdivide graph048 9 0 15) ≃g graph136 where
  toEquiv := vertices048_136
  map_rel_iff' := by decide +kernel

theorem triangle048_136 :
    (36 : Fin 76) ∈ ring048 ∧ table048.map.edge 36 = 37 ∧
      IsCyclicChain (fun x y => y = table048.map.node x) [37, 51, 38] ∧
      [37, 51, 38].map vertex048 = [0, 15, 9] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks048_136 : ∀ x y : Option (Fin 17),
    lifted marked048 x y ↔ marked136 (insertion048_136 x) (insertion048_136 y) := by
  decide +kernel

def tail048_136 : List (Fin 17) := [1, 2, 3, 4, 5, 6, 7, 8]

theorem lower048_136 : boundary048.reverse.rotate 2 =
    9 :: 0 :: tail048_136 := by decide +kernel

theorem upper048_136 :
    ((BoundaryTriangleRepair.ports (9 : Fin 17) 0 tail048_136).map
      insertion048_136).reverse.rotate 8 = boundary136.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend048_136
    (repair : RepairsContract graph136 marked136 boundary136.reverse) :
    RepairsContract graph048 marked048 boundary048.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower048_136]
  apply descent graph048 marked048 9 0 15 tail048_136
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion048_136
    (lifted marked048) marked136 marks048_136
    _ _ 8 upper048_136 repair


def vertices268_286 : Option (Fin 22) ≃ Fin 23 where
  toFun
    | none => 6
    | some i => ConfigurationTable.lookup "ABCDEFHIJKLMNOPQRSTUVW" i
  invFun i := if i = 6 then none else
    some (ConfigurationTable.lookup "ABCDEFAGHIJKLMNOPQRSTUV" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion268_286 : (subdivide graph268 6 5 16) ≃g graph286 where
  toEquiv := vertices268_286
  map_rel_iff' := by decide +kernel

theorem triangle268_286 :
    (27 : Fin 100) ∈ ring268 ∧ table268.map.edge 27 = 26 ∧
      IsCyclicChain (fun x y => y = table268.map.node x) [26, 25, 28] ∧
      [26, 25, 28].map vertex268 = [5, 16, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks268_286 : ∀ x y : Option (Fin 22),
    lifted marked268 x y ↔ marked286 (insertion268_286 x) (insertion268_286 y) := by
  decide +kernel

def tail268_286 : List (Fin 22) := [4, 3, 2, 1, 0, 12, 11, 10, 9, 8, 7]

theorem lower268_286 : boundary268.reverse.rotate 10 =
    6 :: 5 :: tail268_286 := by decide +kernel

theorem upper268_286 :
    ((BoundaryTriangleRepair.ports (6 : Fin 22) 5 tail268_286).map
      insertion268_286).rotate 4 = boundary286.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend268_286
    (repair : RepairsContract graph286 marked286 boundary286.reverse) :
    RepairsContract graph268 marked268 boundary268.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower268_286]
  apply descent graph268 marked268 6 5 16 tail268_286
    (by decide +kernel) (by decide +kernel)
  exact transport insertion268_286
    (lifted marked268) marked286 marks268_286
    _ _ 4 upper268_286 repair


def vertices409_441 : Option (Fin 22) ≃ Fin 23 where
  toFun
    | none => 4
    | some i => ConfigurationTable.lookup "ABCDFGHIJKLMNOPQRSTUVW" i
  invFun i := if i = 4 then none else
    some (ConfigurationTable.lookup "ABCDAEFGHIJKLMNOPQRSTUV" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion409_441 : (subdivide graph409 3 4 19) ≃g graph441 where
  toEquiv := vertices409_441
  map_rel_iff' := by decide +kernel

theorem triangle409_441 :
    (77 : Fin 102) ∈ ring409 ∧ table409.map.edge 77 = 76 ∧
      IsCyclicChain (fun x y => y = table409.map.node x) [76, 75, 78] ∧
      [76, 75, 78].map vertex409 = [4, 19, 3] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks409_441 : ∀ x y : Option (Fin 22),
    lifted marked409 x y ↔ marked441 (insertion409_441 x) (insertion409_441 y) := by
  decide +kernel

def tail409_441 : List (Fin 22) := [5, 6, 7, 8, 9, 10, 11, 0, 1, 2]

theorem lower409_441 : boundary409.reverse.rotate 11 =
    3 :: 4 :: tail409_441 := by decide +kernel

theorem upper409_441 :
    ((BoundaryTriangleRepair.ports (3 : Fin 22) 4 tail409_441).map
      insertion409_441).rotate 0 = boundary441.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend409_441
    (repair : RepairsContract graph441 marked441 boundary441.reverse) :
    RepairsContract graph409 marked409 boundary409.reverse := by
  apply rotate_back _ _ _ 11
  rw [lower409_441]
  apply descent graph409 marked409 3 4 19 tail409_441
    (by decide +kernel) (by decide +kernel)
  exact transport insertion409_441
    (lifted marked409) marked441 marks409_441
    _ _ 0 upper409_441 repair


def vertices629_630 : Option (Fin 22) ≃ Fin 23 where
  toFun
    | none => 11
    | some i => ConfigurationTable.lookup "ABCDEFGHIJKMNOPQRSTUVW" i
  invFun i := if i = 11 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIJKALMNOPQRSTUV" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion629_630 : (subdivide graph629 11 10 19) ≃g graph630 where
  toEquiv := vertices629_630
  map_rel_iff' := by decide +kernel

theorem triangle629_630 :
    (59 : Fin 100) ∈ ring629 ∧ table629.map.edge 59 = 58 ∧
      IsCyclicChain (fun x y => y = table629.map.node x) [58, 57, 60] ∧
      [58, 57, 60].map vertex629 = [10, 19, 11] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks629_630 : ∀ x y : Option (Fin 22),
    lifted marked629 x y ↔ marked630 (insertion629_630 x) (insertion629_630 y) := by
  decide +kernel

def tail629_630 : List (Fin 22) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12]

theorem lower629_630 : boundary629.reverse.rotate 4 =
    11 :: 10 :: tail629_630 := by decide +kernel

theorem upper629_630 :
    ((BoundaryTriangleRepair.ports (11 : Fin 22) 10 tail629_630).map
      insertion629_630).reverse.rotate 1 = boundary630.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend629_630
    (repair : RepairsContract graph630 marked630 boundary630.reverse) :
    RepairsContract graph629 marked629 boundary629.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower629_630]
  apply descent graph629 marked629 11 10 19 tail629_630
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion629_630
    (lifted marked629) marked630 marks629_630
    _ _ 1 upper629_630 repair


theorem base042 : CfReducible selected042 := by
  change CfReducible cf042
  exact Bulk.Cfg041.reducible 41 (by decide) (by decide)

theorem repair042 : RepairsContract graph042 marked042 boundary042.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base042.coclosure et ((source042 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace042 es).mp hs,ho⟩


theorem base136 : CfReducible selected136 := by
  change CfReducible cf136
  exact Bulk.Cfg135.reducible 135 (by decide) (by decide)

theorem repair136 : RepairsContract graph136 marked136 boundary136.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base136.coclosure et ((source136 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace136 es).mp hs,ho⟩


theorem base286 : CfReducible selected286 := by
  change CfReducible cf286
  exact Bulk.Hyb285.reducible 285 (by decide) (by decide)

theorem repair286 : RepairsContract graph286 marked286 boundary286.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base286.coclosure et ((source286 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace286 es).mp hs,ho⟩


theorem base345 : CfReducible selected345 := by
  change CfReducible cf345
  exact Bulk.Cfg344.reducible 344 (by decide) (by decide)

theorem repair345 : RepairsContract graph345 marked345 boundary345.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base345.coclosure et ((source345 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace345 es).mp hs,ho⟩


theorem base441 : CfReducible selected441 := by
  change CfReducible cf441
  exact Bulk.Cfg440.reducible 440 (by decide) (by decide)

theorem repair441 : RepairsContract graph441 marked441 boundary441.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base441.coclosure et ((source441 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace441 es).mp hs,ho⟩


theorem base630 : CfReducible selected630 := by
  change CfReducible cf630
  exact Bulk.Hyb629.reducible 629 (by decide) (by decide)

theorem repair630 : RepairsContract graph630 marked630 boundary630.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base630.coclosure et ((source630 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace630 es).mp hs,ho⟩


theorem repair332 : RepairsContract graph332 marked332 boundary332.reverse :=
  descend332_345 repair345

theorem reducible332 : CfReducible selected332 := by
  refine ⟨valid332,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair332 et ((source332 et).mp ht) outside closed start
  exact ⟨es,(ringTrace332 es).mpr hs,ho⟩


theorem repair326 : RepairsContract graph326 marked326 boundary326.reverse :=
  descend326_332 repair332

theorem reducible326 : CfReducible selected326 := by
  refine ⟨valid326,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair326 et ((source326 et).mp ht) outside closed start
  exact ⟨es,(ringTrace326 es).mpr hs,ho⟩


theorem repair331 : RepairsContract graph331 marked331 boundary331.reverse :=
  descend331_345 repair345

theorem reducible331 : CfReducible selected331 := by
  refine ⟨valid331,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair331 et ((source331 et).mp ht) outside closed start
  exact ⟨es,(ringTrace331 es).mpr hs,ho⟩


theorem repair030 : RepairsContract graph030 marked030 boundary030.reverse :=
  descend030_042 repair042

theorem reducible030 : CfReducible selected030 := by
  refine ⟨valid030,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair030 et ((source030 et).mp ht) outside closed start
  exact ⟨es,(ringTrace030 es).mpr hs,ho⟩


theorem repair048 : RepairsContract graph048 marked048 boundary048.reverse :=
  descend048_136 repair136

theorem reducible048 : CfReducible selected048 := by
  refine ⟨valid048,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair048 et ((source048 et).mp ht) outside closed start
  exact ⟨es,(ringTrace048 es).mpr hs,ho⟩


theorem repair268 : RepairsContract graph268 marked268 boundary268.reverse :=
  descend268_286 repair286

theorem reducible268 : CfReducible selected268 := by
  refine ⟨valid268,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair268 et ((source268 et).mp ht) outside closed start
  exact ⟨es,(ringTrace268 es).mpr hs,ho⟩


theorem repair409 : RepairsContract graph409 marked409 boundary409.reverse :=
  descend409_441 repair441

theorem reducible409 : CfReducible selected409 := by
  refine ⟨valid409,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair409 et ((source409 et).mp ht) outside closed start
  exact ⟨es,(ringTrace409 es).mpr hs,ho⟩


theorem repair629 : RepairsContract graph629 marked629 boundary629.reverse :=
  descend629_630 repair630

theorem reducible629 : CfReducible selected629 := by
  refine ⟨valid629,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair629 et ((source629 et).mp ht) outside closed start
  exact ⟨es,(ringTrace629 es).mpr hs,ho⟩


end FourColor.TriangleChainBRepair
