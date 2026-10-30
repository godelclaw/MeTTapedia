import MettapediaFourColor.TriangleChainCInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Grp11_00
import FourColor.Bulk.Cfg.Hyb151
import FourColor.Bulk.Cfg.Grp14_13
import FourColor.Bulk.Cfg.Grp13_08
import FourColor.Bulk.Cfg.Grp14_20

/-!
# Composable repairs by deleting an unselected boundary triangle

Each lower configuration inherits a retained upper repair through the
same boundary-triangle theorem. Complete contracted assignments and the
joint relation of one common exterior survive the transport. No independent
lower colouring certificate is used.
-/

namespace FourColor.TriangleChainCRepair

open Color TriangleChainCInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision
set_option maxRecDepth 32768


def marked037 (x y : Fin 16) : Prop :=
  (x = 0 ∧ y = 10) ∨ (x = 10 ∧ y = 0) ∨
  (x = 2 ∧ y = 10) ∨ (x = 10 ∧ y = 2) ∨
  (x = 4 ∧ y = 12) ∨ (x = 12 ∧ y = 4) ∨
  (x = 10 ∧ y = 12) ∨ (x = 12 ∧ y = 10)
instance (x y) : Decidable (marked037 x y) := by unfold marked037; infer_instance

theorem marks037 : ∀ d : Fin 70,
    marked037 (vertex037 d) (vertex037 (table037.map.edge d)) ↔
      d ∈ table037.map.insertE darts037 := by decide +kernel

theorem source037 (et : List Color) :
    (cfmap selected037).map.CcRingTrace (cfcontract selected037)
      (cfring selected037).reverse et ↔
      ContractTrace graph037 marked037 boundary037.reverse et := by
  rw [contractTrace037]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces037 marked037 darts037
      marks037).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces037 marked037 darts037
      marks037 k,hk⟩


def marked116 (x y : Fin 17) : Prop :=
  (x = 0 ∧ y = 11) ∨ (x = 11 ∧ y = 0) ∨
  (x = 2 ∧ y = 11) ∨ (x = 11 ∧ y = 2) ∨
  (x = 9 ∧ y = 14) ∨ (x = 14 ∧ y = 9) ∨
  (x = 11 ∧ y = 14) ∨ (x = 14 ∧ y = 11)
instance (x y) : Decidable (marked116 x y) := by unfold marked116; infer_instance

theorem marks116 : ∀ d : Fin 74,
    marked116 (vertex116 d) (vertex116 (table116.map.edge d)) ↔
      d ∈ table116.map.insertE darts116 := by decide +kernel

theorem source116 (et : List Color) :
    (cfmap selected116).map.CcRingTrace (cfcontract selected116)
      (cfring selected116).reverse et ↔
      ContractTrace graph116 marked116 boundary116.reverse et := by
  rw [contractTrace116]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces116 marked116 darts116
      marks116).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces116 marked116 darts116
      marks116 k,hk⟩


def marked128 (x y : Fin 20) : Prop :=
  (x = 0 ∧ y = 12) ∨ (x = 12 ∧ y = 0) ∨
  (x = 2 ∧ y = 14) ∨ (x = 14 ∧ y = 2) ∨
  (x = 4 ∧ y = 14) ∨ (x = 14 ∧ y = 4) ∨
  (x = 6 ∧ y = 12) ∨ (x = 12 ∧ y = 6)
instance (x y) : Decidable (marked128 x y) := by unfold marked128; infer_instance

theorem marks128 : ∀ d : Fin 90,
    marked128 (vertex128 d) (vertex128 (table128.map.edge d)) ↔
      d ∈ table128.map.insertE darts128 := by decide +kernel

theorem source128 (et : List Color) :
    (cfmap selected128).map.CcRingTrace (cfcontract selected128)
      (cfring selected128).reverse et ↔
      ContractTrace graph128 marked128 boundary128.reverse et := by
  rw [contractTrace128]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces128 marked128 darts128
      marks128).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces128 marked128 darts128
      marks128 k,hk⟩


def marked152 (x y : Fin 21) : Prop :=
  (x = 0 ∧ y = 13) ∨ (x = 13 ∧ y = 0) ∨
  (x = 2 ∧ y = 15) ∨ (x = 15 ∧ y = 2) ∨
  (x = 4 ∧ y = 15) ∨ (x = 15 ∧ y = 4) ∨
  (x = 6 ∧ y = 13) ∨ (x = 13 ∧ y = 6)
instance (x y) : Decidable (marked152 x y) := by unfold marked152; infer_instance

theorem marks152 : ∀ d : Fin 94,
    marked152 (vertex152 d) (vertex152 (table152.map.edge d)) ↔
      d ∈ table152.map.insertE darts152 := by decide +kernel

theorem source152 (et : List Color) :
    (cfmap selected152).map.CcRingTrace (cfcontract selected152)
      (cfring selected152).reverse et ↔
      ContractTrace graph152 marked152 boundary152.reverse et := by
  rw [contractTrace152]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces152 marked152 darts152
      marks152).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces152 marked152 darts152
      marks152 k,hk⟩


def marked276 (x y : Fin 22) : Prop :=
  (x = 0 ∧ y = 13) ∨ (x = 13 ∧ y = 0) ∨
  (x = 2 ∧ y = 13) ∨ (x = 13 ∧ y = 2) ∨
  (x = 13 ∧ y = 16) ∨ (x = 16 ∧ y = 13)
instance (x y) : Decidable (marked276 x y) := by unfold marked276; infer_instance

theorem marks276 : ∀ d : Fin 100,
    marked276 (vertex276 d) (vertex276 (table276.map.edge d)) ↔
      d ∈ table276.map.insertE darts276 := by decide +kernel

theorem source276 (et : List Color) :
    (cfmap selected276).map.CcRingTrace (cfcontract selected276)
      (cfring selected276).reverse et ↔
      ContractTrace graph276 marked276 boundary276.reverse et := by
  rw [contractTrace276]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces276 marked276 darts276
      marks276).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces276 marked276 darts276
      marks276 k,hk⟩


def marked321 (x y : Fin 23) : Prop :=
  (x = 0 ∧ y = 14) ∨ (x = 14 ∧ y = 0) ∨
  (x = 2 ∧ y = 14) ∨ (x = 14 ∧ y = 2) ∨
  (x = 14 ∧ y = 17) ∨ (x = 17 ∧ y = 14)
instance (x y) : Decidable (marked321 x y) := by unfold marked321; infer_instance

theorem marks321 : ∀ d : Fin 104,
    marked321 (vertex321 d) (vertex321 (table321.map.edge d)) ↔
      d ∈ table321.map.insertE darts321 := by decide +kernel

theorem source321 (et : List Color) :
    (cfmap selected321).map.CcRingTrace (cfcontract selected321)
      (cfring selected321).reverse et ↔
      ContractTrace graph321 marked321 boundary321.reverse et := by
  rw [contractTrace321]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces321 marked321 darts321
      marks321).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces321 marked321 darts321
      marks321 k,hk⟩


def marked333 (x y : Fin 20) : Prop :=
  (x = 11 ∧ y = 15) ∨ (x = 15 ∧ y = 11)
instance (x y) : Decidable (marked333 x y) := by unfold marked333; infer_instance

theorem marks333 : ∀ d : Fin 92,
    marked333 (vertex333 d) (vertex333 (table333.map.edge d)) ↔
      d ∈ table333.map.insertE darts333 := by decide +kernel

theorem source333 (et : List Color) :
    (cfmap selected333).map.CcRingTrace (cfcontract selected333)
      (cfring selected333).reverse et ↔
      ContractTrace graph333 marked333 boundary333.reverse et := by
  rw [contractTrace333]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces333 marked333 darts333
      marks333).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces333 marked333 darts333
      marks333 k,hk⟩


def marked351 (x y : Fin 21) : Prop :=
  (x = 12 ∧ y = 16) ∨ (x = 16 ∧ y = 12)
instance (x y) : Decidable (marked351 x y) := by unfold marked351; infer_instance

theorem marks351 : ∀ d : Fin 96,
    marked351 (vertex351 d) (vertex351 (table351.map.edge d)) ↔
      d ∈ table351.map.insertE darts351 := by decide +kernel

theorem source351 (et : List Color) :
    (cfmap selected351).map.CcRingTrace (cfcontract selected351)
      (cfring selected351).reverse et ↔
      ContractTrace graph351 marked351 boundary351.reverse et := by
  rw [contractTrace351]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces351 marked351 darts351
      marks351).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces351 marked351 darts351
      marks351 k,hk⟩


def marked353 (x y : Fin 21) : Prop :=
  (x = 12 ∧ y = 16) ∨ (x = 16 ∧ y = 12)
instance (x y) : Decidable (marked353 x y) := by unfold marked353; infer_instance

theorem marks353 : ∀ d : Fin 96,
    marked353 (vertex353 d) (vertex353 (table353.map.edge d)) ↔
      d ∈ table353.map.insertE darts353 := by decide +kernel

theorem source353 (et : List Color) :
    (cfmap selected353).map.CcRingTrace (cfcontract selected353)
      (cfring selected353).reverse et ↔
      ContractTrace graph353 marked353 boundary353.reverse et := by
  rw [contractTrace353]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces353 marked353 darts353
      marks353).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces353 marked353 darts353
      marks353 k,hk⟩


def marked373 (x y : Fin 22) : Prop :=
  (x = 13 ∧ y = 17) ∨ (x = 17 ∧ y = 13)
instance (x y) : Decidable (marked373 x y) := by unfold marked373; infer_instance

theorem marks373 : ∀ d : Fin 100,
    marked373 (vertex373 d) (vertex373 (table373.map.edge d)) ↔
      d ∈ table373.map.insertE darts373 := by decide +kernel

theorem source373 (et : List Color) :
    (cfmap selected373).map.CcRingTrace (cfcontract selected373)
      (cfring selected373).reverse et ↔
      ContractTrace graph373 marked373 boundary373.reverse et := by
  rw [contractTrace373]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces373 marked373 darts373
      marks373).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces373 marked373 darts373
      marks373 k,hk⟩


def marked525 (x y : Fin 22) : Prop :=
  (x = 9 ∧ y = 17) ∨ (x = 17 ∧ y = 9) ∨
  (x = 13 ∧ y = 17) ∨ (x = 17 ∧ y = 13) ∨
  (x = 17 ∧ y = 20) ∨ (x = 20 ∧ y = 17)
instance (x y) : Decidable (marked525 x y) := by unfold marked525; infer_instance

theorem marks525 : ∀ d : Fin 100,
    marked525 (vertex525 d) (vertex525 (table525.map.edge d)) ↔
      d ∈ table525.map.insertE darts525 := by decide +kernel

theorem source525 (et : List Color) :
    (cfmap selected525).map.CcRingTrace (cfcontract selected525)
      (cfring selected525).reverse et ↔
      ContractTrace graph525 marked525 boundary525.reverse et := by
  rw [contractTrace525]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces525 marked525 darts525
      marks525).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces525 marked525 darts525
      marks525 k,hk⟩


def marked534 (x y : Fin 23) : Prop :=
  (x = 5 ∧ y = 16) ∨ (x = 16 ∧ y = 5) ∨
  (x = 14 ∧ y = 16) ∨ (x = 16 ∧ y = 14) ∨
  (x = 16 ∧ y = 21) ∨ (x = 21 ∧ y = 16)
instance (x y) : Decidable (marked534 x y) := by unfold marked534; infer_instance

theorem marks534 : ∀ d : Fin 104,
    marked534 (vertex534 d) (vertex534 (table534.map.edge d)) ↔
      d ∈ table534.map.insertE darts534 := by decide +kernel

theorem source534 (et : List Color) :
    (cfmap selected534).map.CcRingTrace (cfcontract selected534)
      (cfring selected534).reverse et ↔
      ContractTrace graph534 marked534 boundary534.reverse et := by
  rw [contractTrace534]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces534 marked534 darts534
      marks534).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces534 marked534 darts534
      marks534 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def vertices353_373 : Option (Fin 21) ≃ Fin 22 where
  toFun
    | none => 9
    | some i => ConfigurationTable.lookup "ABCDEFGHIKLMNOPQRSTUV" i
  invFun i := if i = 9 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIAJKLMNOPQRSTU" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion353_373 : (subdivide graph353 8 9 17) ≃g graph373 where
  toEquiv := vertices353_373
  map_rel_iff' := by decide +kernel

theorem triangle353_373 :
    (43 : Fin 96) ∈ ring353 ∧ table353.map.edge 43 = 42 ∧
      IsCyclicChain (fun x y => y = table353.map.node x) [42, 41, 67] ∧
      [42, 41, 67].map vertex353 = [9, 17, 8] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks353_373 : ∀ x y : Option (Fin 21),
    lifted marked353 x y ↔ marked373 (insertion353_373 x) (insertion353_373 y) := by
  decide +kernel

def tail353_373 : List (Fin 21) := [10, 11, 0, 1, 2, 3, 4, 5, 6, 7]

theorem lower353_373 : boundary353.reverse.rotate 8 =
    8 :: 9 :: tail353_373 := by decide +kernel

theorem upper353_373 :
    ((BoundaryTriangleRepair.ports (8 : Fin 21) 9 tail353_373).map
      insertion353_373).reverse.rotate 5 = boundary373.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend353_373
    (repair : RepairsContract graph373 marked373 boundary373.reverse) :
    RepairsContract graph353 marked353 boundary353.reverse := by
  apply rotate_back _ _ _ 8
  rw [lower353_373]
  apply descent graph353 marked353 8 9 17 tail353_373
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion353_373
    (lifted marked353) marked373 marks353_373
    _ _ 5 upper353_373 repair


def vertices333_353 : Option (Fin 20) ≃ Fin 21 where
  toFun
    | none => 3
    | some i => ConfigurationTable.lookup "ABCEFGHIJKLMNOPQRSTU" i
  invFun i := if i = 3 then none else
    some (ConfigurationTable.lookup "ABCADEFGHIJKLMNOPQRST" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion333_353 : (subdivide graph333 2 3 13) ≃g graph353 where
  toEquiv := vertices333_353
  map_rel_iff' := by decide +kernel

theorem triangle333_353 :
    (62 : Fin 92) ∈ ring333 ∧ table333.map.edge 62 = 63 ∧
      IsCyclicChain (fun x y => y = table333.map.node x) [63, 77, 64] ∧
      [63, 77, 64].map vertex333 = [3, 13, 2] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks333_353 : ∀ x y : Option (Fin 20),
    lifted marked333 x y ↔ marked353 (insertion333_353 x) (insertion333_353 y) := by
  decide +kernel

def tail333_353 : List (Fin 20) := [4, 5, 6, 7, 8, 9, 10, 0, 1]

theorem lower333_353 : boundary333.reverse.rotate 10 =
    2 :: 3 :: tail333_353 := by decide +kernel

theorem upper333_353 :
    ((BoundaryTriangleRepair.ports (2 : Fin 20) 3 tail333_353).map
      insertion333_353).rotate 10 = boundary353.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend333_353
    (repair : RepairsContract graph353 marked353 boundary353.reverse) :
    RepairsContract graph333 marked333 boundary333.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower333_353]
  apply descent graph333 marked333 2 3 13 tail333_353
    (by decide +kernel) (by decide +kernel)
  exact transport insertion333_353
    (lifted marked333) marked353 marks333_353
    _ _ 10 upper333_353 repair


def vertices351_373 : Option (Fin 21) ≃ Fin 22 where
  toFun
    | none => 3
    | some i => ConfigurationTable.lookup "ABCEFGHIJKLMNOPQRSTUV" i
  invFun i := if i = 3 then none else
    some (ConfigurationTable.lookup "ABCADEFGHIJKLMNOPQRSTU" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion351_373 : (subdivide graph351 3 2 14) ≃g graph373 where
  toEquiv := vertices351_373
  map_rel_iff' := by decide +kernel

theorem triangle351_373 :
    (43 : Fin 96) ∈ ring351 ∧ table351.map.edge 43 = 42 ∧
      IsCyclicChain (fun x y => y = table351.map.node x) [42, 41, 60] ∧
      [42, 41, 60].map vertex351 = [2, 14, 3] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks351_373 : ∀ x y : Option (Fin 21),
    lifted marked351 x y ↔ marked373 (insertion351_373 x) (insertion351_373 y) := by
  decide +kernel

def tail351_373 : List (Fin 21) := [1, 0, 11, 10, 9, 8, 7, 6, 5, 4]

theorem lower351_373 : boundary351.reverse.rotate 2 =
    3 :: 2 :: tail351_373 := by decide +kernel

theorem upper351_373 :
    ((BoundaryTriangleRepair.ports (3 : Fin 21) 2 tail351_373).map
      insertion351_373).rotate 2 = boundary373.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend351_373
    (repair : RepairsContract graph373 marked373 boundary373.reverse) :
    RepairsContract graph351 marked351 boundary351.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower351_373]
  apply descent graph351 marked351 3 2 14 tail351_373
    (by decide +kernel) (by decide +kernel)
  exact transport insertion351_373
    (lifted marked351) marked373 marks351_373
    _ _ 2 upper351_373 repair


def vertices037_116 : Option (Fin 16) ≃ Fin 17 where
  toFun
    | none => 8
    | some i => ConfigurationTable.lookup "CBAKJHGFEDLPONMQ" i
  invFun i := if i = 8 then none else
    some (ConfigurationTable.lookup "CBAJIHGFAEDKONMLP" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion037_116 : (subdivide graph037 4 5 12) ≃g graph116 where
  toEquiv := vertices037_116
  map_rel_iff' := by decide +kernel

theorem triangle037_116 :
    (32 : Fin 70) ∈ ring037 ∧ table037.map.edge 32 = 33 ∧
      IsCyclicChain (fun x y => y = table037.map.node x) [33, 41, 34] ∧
      [33, 41, 34].map vertex037 = [5, 12, 4] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks037_116 : ∀ x y : Option (Fin 16),
    lifted marked037 x y ↔ marked116 (insertion037_116 x) (insertion037_116 y) := by
  decide +kernel

def tail037_116 : List (Fin 16) := [6, 7, 8, 9, 0, 1, 2, 3]

theorem lower037_116 : boundary037.reverse.rotate 4 =
    4 :: 5 :: tail037_116 := by decide +kernel

theorem upper037_116 :
    ((BoundaryTriangleRepair.ports (4 : Fin 16) 5 tail037_116).map
      insertion037_116).rotate 7 = boundary116.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend037_116
    (repair : RepairsContract graph116 marked116 boundary116.reverse) :
    RepairsContract graph037 marked037 boundary037.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower037_116]
  apply descent graph037 marked037 4 5 12 tail037_116
    (by decide +kernel) (by decide +kernel)
  exact transport insertion037_116
    (lifted marked037) marked116 marks037_116
    _ _ 7 upper037_116 repair


def vertices128_152 : Option (Fin 20) ≃ Fin 21 where
  toFun
    | none => 8
    | some i => ConfigurationTable.lookup "ABCDEFGHJKLMNOPQRSTU" i
  invFun i := if i = 8 then none else
    some (ConfigurationTable.lookup "ABCDEFGHAIJKLMNOPQRST" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion128_152 : (subdivide graph128 8 7 18) ≃g graph152 where
  toEquiv := vertices128_152
  map_rel_iff' := by decide +kernel

theorem triangle128_152 :
    (60 : Fin 90) ∈ ring128 ∧ table128.map.edge 60 = 61 ∧
      IsCyclicChain (fun x y => y = table128.map.node x) [61, 71, 62] ∧
      [61, 71, 62].map vertex128 = [7, 18, 8] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks128_152 : ∀ x y : Option (Fin 20),
    lifted marked128 x y ↔ marked152 (insertion128_152 x) (insertion128_152 y) := by
  decide +kernel

def tail128_152 : List (Fin 20) := [6, 5, 4, 3, 2, 1, 0, 11, 10, 9]

theorem lower128_152 : boundary128.reverse.rotate 6 =
    8 :: 7 :: tail128_152 := by decide +kernel

theorem upper128_152 :
    ((BoundaryTriangleRepair.ports (8 : Fin 20) 7 tail128_152).map
      insertion128_152).rotate 7 = boundary152.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend128_152
    (repair : RepairsContract graph152 marked152 boundary152.reverse) :
    RepairsContract graph128 marked128 boundary128.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower128_152]
  apply descent graph128 marked128 8 7 18 tail128_152
    (by decide +kernel) (by decide +kernel)
  exact transport insertion128_152
    (lifted marked128) marked152 marks128_152
    _ _ 7 upper128_152 repair


def vertices276_321 : Option (Fin 22) ≃ Fin 23 where
  toFun
    | none => 8
    | some i => ConfigurationTable.lookup "ABCDEFGHJKLMNOPQRSTUVW" i
  invFun i := if i = 8 then none else
    some (ConfigurationTable.lookup "ABCDEFGHAIJKLMNOPQRSTUV" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion276_321 : (subdivide graph276 8 7 16) ≃g graph321 where
  toEquiv := vertices276_321
  map_rel_iff' := by decide +kernel

theorem triangle276_321 :
    (62 : Fin 100) ∈ ring276 ∧ table276.map.edge 62 = 63 ∧
      IsCyclicChain (fun x y => y = table276.map.node x) [63, 73, 64] ∧
      [63, 73, 64].map vertex276 = [7, 16, 8] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks276_321 : ∀ x y : Option (Fin 22),
    lifted marked276 x y ↔ marked321 (insertion276_321 x) (insertion276_321 y) := by
  decide +kernel

def tail276_321 : List (Fin 22) := [6, 5, 4, 3, 2, 1, 0, 12, 11, 10, 9]

theorem lower276_321 : boundary276.reverse.rotate 7 =
    8 :: 7 :: tail276_321 := by decide +kernel

theorem upper276_321 :
    ((BoundaryTriangleRepair.ports (8 : Fin 22) 7 tail276_321).map
      insertion276_321).reverse.rotate 4 = boundary321.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend276_321
    (repair : RepairsContract graph321 marked321 boundary321.reverse) :
    RepairsContract graph276 marked276 boundary276.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower276_321]
  apply descent graph276 marked276 8 7 16 tail276_321
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion276_321
    (lifted marked276) marked321 marks276_321
    _ _ 4 upper276_321 repair


def vertices525_534 : Option (Fin 22) ≃ Fin 23 where
  toFun
    | none => 13
    | some i => ConfigurationTable.lookup "BAMLKJIHGFEDCOTSRQPWVU" i
  invFun i := if i = 13 then none else
    some (ConfigurationTable.lookup "BAMLKJIHGFEDCANSRQPOVUT" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion525_534 : (subdivide graph525 1 2 14) ≃g graph534 where
  toEquiv := vertices525_534
  map_rel_iff' := by decide +kernel

theorem triangle525_534 :
    (53 : Fin 100) ∈ ring525 ∧ table525.map.edge 53 = 52 ∧
      IsCyclicChain (fun x y => y = table525.map.node x) [52, 51, 54] ∧
      [52, 51, 54].map vertex525 = [2, 14, 1] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks525_534 : ∀ x y : Option (Fin 22),
    lifted marked525 x y ↔ marked534 (insertion525_534 x) (insertion525_534 y) := by
  decide +kernel

def tail525_534 : List (Fin 22) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]

theorem lower525_534 : boundary525.reverse.rotate 4 =
    1 :: 2 :: tail525_534 := by decide +kernel

theorem upper525_534 :
    ((BoundaryTriangleRepair.ports (1 : Fin 22) 2 tail525_534).map
      insertion525_534).reverse.rotate 1 = boundary534.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend525_534
    (repair : RepairsContract graph534 marked534 boundary534.reverse) :
    RepairsContract graph525 marked525 boundary525.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower525_534]
  apply descent graph525 marked525 1 2 14 tail525_534
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion525_534
    (lifted marked525) marked534 marks525_534
    _ _ 1 upper525_534 repair


theorem base116 : CfReducible selected116 := by
  change CfReducible cf116
  exact Bulk.Cfg115.reducible 115 (by decide) (by decide)

theorem repair116 : RepairsContract graph116 marked116 boundary116.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base116.coclosure et ((source116 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace116 es).mp hs,ho⟩


theorem base152 : CfReducible selected152 := by
  change CfReducible cf152
  exact Bulk.Hyb151.reducible 151 (by decide) (by decide)

theorem repair152 : RepairsContract graph152 marked152 boundary152.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base152.coclosure et ((source152 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace152 es).mp hs,ho⟩


theorem base321 : CfReducible selected321 := by
  change CfReducible cf321
  exact Bulk.Cfg320.reducible 320 (by decide) (by decide)

theorem repair321 : RepairsContract graph321 marked321 boundary321.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base321.coclosure et ((source321 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace321 es).mp hs,ho⟩


theorem base373 : CfReducible selected373 := by
  change CfReducible cf373
  exact Bulk.Cfg372.reducible 372 (by decide) (by decide)

theorem repair373 : RepairsContract graph373 marked373 boundary373.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base373.coclosure et ((source373 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace373 es).mp hs,ho⟩


theorem base534 : CfReducible selected534 := by
  change CfReducible cf534
  exact Bulk.Cfg533.reducible 533 (by decide) (by decide)

theorem repair534 : RepairsContract graph534 marked534 boundary534.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base534.coclosure et ((source534 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace534 es).mp hs,ho⟩


theorem repair353 : RepairsContract graph353 marked353 boundary353.reverse :=
  descend353_373 repair373

theorem reducible353 : CfReducible selected353 := by
  refine ⟨valid353,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair353 et ((source353 et).mp ht) outside closed start
  exact ⟨es,(ringTrace353 es).mpr hs,ho⟩


theorem repair333 : RepairsContract graph333 marked333 boundary333.reverse :=
  descend333_353 repair353

theorem reducible333 : CfReducible selected333 := by
  refine ⟨valid333,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair333 et ((source333 et).mp ht) outside closed start
  exact ⟨es,(ringTrace333 es).mpr hs,ho⟩


theorem repair351 : RepairsContract graph351 marked351 boundary351.reverse :=
  descend351_373 repair373

theorem reducible351 : CfReducible selected351 := by
  refine ⟨valid351,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair351 et ((source351 et).mp ht) outside closed start
  exact ⟨es,(ringTrace351 es).mpr hs,ho⟩


theorem repair037 : RepairsContract graph037 marked037 boundary037.reverse :=
  descend037_116 repair116

theorem reducible037 : CfReducible selected037 := by
  refine ⟨valid037,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair037 et ((source037 et).mp ht) outside closed start
  exact ⟨es,(ringTrace037 es).mpr hs,ho⟩


theorem repair128 : RepairsContract graph128 marked128 boundary128.reverse :=
  descend128_152 repair152

theorem reducible128 : CfReducible selected128 := by
  refine ⟨valid128,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair128 et ((source128 et).mp ht) outside closed start
  exact ⟨es,(ringTrace128 es).mpr hs,ho⟩


theorem repair276 : RepairsContract graph276 marked276 boundary276.reverse :=
  descend276_321 repair321

theorem reducible276 : CfReducible selected276 := by
  refine ⟨valid276,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair276 et ((source276 et).mp ht) outside closed start
  exact ⟨es,(ringTrace276 es).mpr hs,ho⟩


theorem repair525 : RepairsContract graph525 marked525 boundary525.reverse :=
  descend525_534 repair534

theorem reducible525 : CfReducible selected525 := by
  refine ⟨valid525,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair525 et ((source525 et).mp ht) outside closed start
  exact ⟨es,(ringTrace525 es).mpr hs,ho⟩


end FourColor.TriangleChainCRepair
