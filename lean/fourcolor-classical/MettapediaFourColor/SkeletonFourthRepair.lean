import MettapediaFourColor.SkeletonFourthInputs
import MettapediaFourColor.ConfigurationContractRepair
import FourColor.Bulk.Cfg.Hyb259
import FourColor.Bulk.Cfg.Hyb280
import FourColor.Bulk.Cfg.Grp13_11

/-!
# Shared native contraction repairs inside one skeleton

Each lower member is obtained from a retained reference member by deleting
one actual boundary triangle. Selected edges include all contracted exterior
attachments, not only internal edges. One complete assignment, ordered ring
and common exterior are retained at every descent.

This applies the same graph-operation law; it does not assume numerical
degree monotonicity or classify arbitrary attachments by interior shape.
-/

namespace FourColor.SkeletonFourthRepair

open Color SkeletonFourthInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked153 (x y : Fin 20) : Prop := (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked153 x y) := by unfold marked153; infer_instance

theorem marks153 : ∀ d : Fin 90,
    marked153 (vertex153 d) (vertex153 (table153.map.edge d)) ↔
      d ∈ table153.map.insertE darts153 := by decide +kernel

theorem source153 (et : List Color) :
    (cfmap selected153).map.CcRingTrace (cfcontract selected153)
      (cfring selected153).reverse et ↔
      ContractTrace graph153 marked153 boundary153.reverse et := by
  rw [contractTrace153]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces153 marked153 darts153
      marks153).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces153 marked153 darts153
      marks153 k,hk⟩


def marked178 (x y : Fin 21) : Prop :=
  (x=0 ∧ y=13) ∨
  (x=13 ∧ y=0) ∨
  (x=13 ∧ y=15) ∨
  (x=15 ∧ y=13) ∨
  (x=13 ∧ y=17) ∨
  (x=17 ∧ y=13)
instance (x y) : Decidable (marked178 x y) := by unfold marked178; infer_instance

theorem marks178 : ∀ d : Fin 94,
    marked178 (vertex178 d) (vertex178 (table178.map.edge d)) ↔
      d ∈ table178.map.insertE darts178 := by decide +kernel

theorem source178 (et : List Color) :
    (cfmap selected178).map.CcRingTrace (cfcontract selected178)
      (cfring selected178).reverse et ↔
      ContractTrace graph178 marked178 boundary178.reverse et := by
  rw [contractTrace178]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces178 marked178 darts178
      marks178).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces178 marked178 darts178
      marks178 k,hk⟩


def marked245 (x y : Fin 20) : Prop := (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked245 x y) := by unfold marked245; infer_instance

theorem marks245 : ∀ d : Fin 90,
    marked245 (vertex245 d) (vertex245 (table245.map.edge d)) ↔
      d ∈ table245.map.insertE darts245 := by decide +kernel

theorem source245 (et : List Color) :
    (cfmap selected245).map.CcRingTrace (cfcontract selected245)
      (cfring selected245).reverse et ↔
      ContractTrace graph245 marked245 boundary245.reverse et := by
  rw [contractTrace245]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces245 marked245 darts245
      marks245).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces245 marked245 darts245
      marks245 k,hk⟩


def marked252 (x y : Fin 21) : Prop :=
  (x=0 ∧ y=13) ∨
  (x=13 ∧ y=0) ∨
  (x=13 ∧ y=15) ∨
  (x=15 ∧ y=13) ∨
  (x=13 ∧ y=17) ∨
  (x=17 ∧ y=13)
instance (x y) : Decidable (marked252 x y) := by unfold marked252; infer_instance

theorem marks252 : ∀ d : Fin 94,
    marked252 (vertex252 d) (vertex252 (table252.map.edge d)) ↔
      d ∈ table252.map.insertE darts252 := by decide +kernel

theorem source252 (et : List Color) :
    (cfmap selected252).map.CcRingTrace (cfcontract selected252)
      (cfring selected252).reverse et ↔
      ContractTrace graph252 marked252 boundary252.reverse et := by
  rw [contractTrace252]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces252 marked252 darts252
      marks252).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces252 marked252 darts252
      marks252 k,hk⟩


def marked260 (x y : Fin 21) : Prop := (x=13 ∧ y=16) ∨ (x=16 ∧ y=13)
instance (x y) : Decidable (marked260 x y) := by unfold marked260; infer_instance

theorem marks260 : ∀ d : Fin 94,
    marked260 (vertex260 d) (vertex260 (table260.map.edge d)) ↔
      d ∈ table260.map.insertE darts260 := by decide +kernel

theorem source260 (et : List Color) :
    (cfmap selected260).map.CcRingTrace (cfcontract selected260)
      (cfring selected260).reverse et ↔
      ContractTrace graph260 marked260 boundary260.reverse et := by
  rw [contractTrace260]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces260 marked260 darts260
      marks260).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces260 marked260 darts260
      marks260 k,hk⟩


def marked281 (x y : Fin 22) : Prop :=
  (x=0 ∧ y=14) ∨
  (x=14 ∧ y=0) ∨
  (x=14 ∧ y=16) ∨
  (x=16 ∧ y=14) ∨
  (x=14 ∧ y=18) ∨
  (x=18 ∧ y=14)
instance (x y) : Decidable (marked281 x y) := by unfold marked281; infer_instance

theorem marks281 : ∀ d : Fin 98,
    marked281 (vertex281 d) (vertex281 (table281.map.edge d)) ↔
      d ∈ table281.map.insertE darts281 := by decide +kernel

theorem source281 (et : List Color) :
    (cfmap selected281).map.CcRingTrace (cfcontract selected281)
      (cfring selected281).reverse et ↔
      ContractTrace graph281 marked281 boundary281.reverse et := by
  rw [contractTrace281]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces281 marked281 darts281
      marks281).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces281 marked281 darts281
      marks281 k,hk⟩


def marked432 (x y : Fin 20) : Prop := (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked432 x y) := by unfold marked432; infer_instance

theorem marks432 : ∀ d : Fin 90,
    marked432 (vertex432 d) (vertex432 (table432.map.edge d)) ↔
      d ∈ table432.map.insertE darts432 := by decide +kernel

theorem source432 (et : List Color) :
    (cfmap selected432).map.CcRingTrace (cfcontract selected432)
      (cfring selected432).reverse et ↔
      ContractTrace graph432 marked432 boundary432.reverse et := by
  rw [contractTrace432]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces432 marked432 darts432
      marks432).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces432 marked432 darts432
      marks432 k,hk⟩


def marked434 (x y : Fin 20) : Prop :=
  (x=0 ∧ y=12) ∨
  (x=12 ∧ y=0) ∨
  (x=8 ∧ y=14) ∨
  (x=14 ∧ y=8) ∨
  (x=10 ∧ y=12) ∨
  (x=12 ∧ y=10) ∨
  (x=12 ∧ y=14) ∨
  (x=14 ∧ y=12)
instance (x y) : Decidable (marked434 x y) := by unfold marked434; infer_instance

theorem marks434 : ∀ d : Fin 90,
    marked434 (vertex434 d) (vertex434 (table434.map.edge d)) ↔
      d ∈ table434.map.insertE darts434 := by decide +kernel

theorem source434 (et : List Color) :
    (cfmap selected434).map.CcRingTrace (cfcontract selected434)
      (cfring selected434).reverse et ↔
      ContractTrace graph434 marked434 boundary434.reverse et := by
  rw [contractTrace434]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces434 marked434 darts434
      marks434).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces434 marked434 darts434
      marks434 k,hk⟩


def marked467 (x y : Fin 21) : Prop := (x=13 ∧ y=16) ∨ (x=16 ∧ y=13)
instance (x y) : Decidable (marked467 x y) := by unfold marked467; infer_instance

theorem marks467 : ∀ d : Fin 94,
    marked467 (vertex467 d) (vertex467 (table467.map.edge d)) ↔
      d ∈ table467.map.insertE darts467 := by decide +kernel

theorem source467 (et : List Color) :
    (cfmap selected467).map.CcRingTrace (cfcontract selected467)
      (cfring selected467).reverse et ↔
      ContractTrace graph467 marked467 boundary467.reverse et := by
  rw [contractTrace467]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces467 marked467 darts467
      marks467).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces467 marked467 darts467
      marks467 k,hk⟩


def marked469 (x y : Fin 21) : Prop :=
  (x=0 ∧ y=13) ∨
  (x=13 ∧ y=0) ∨
  (x=9 ∧ y=15) ∨
  (x=15 ∧ y=9) ∨
  (x=11 ∧ y=13) ∨
  (x=13 ∧ y=11) ∨
  (x=13 ∧ y=15) ∨
  (x=15 ∧ y=13)
instance (x y) : Decidable (marked469 x y) := by unfold marked469; infer_instance

theorem marks469 : ∀ d : Fin 94,
    marked469 (vertex469 d) (vertex469 (table469.map.edge d)) ↔
      d ∈ table469.map.insertE darts469 := by decide +kernel

theorem source469 (et : List Color) :
    (cfmap selected469).map.CcRingTrace (cfcontract selected469)
      (cfring selected469).reverse et ↔
      ContractTrace graph469 marked469 boundary469.reverse et := by
  rw [contractTrace469]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces469 marked469 darts469
      marks469).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces469 marked469 darts469
      marks469 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def insertion153_260 : (subdivide graph153 5 4 16) ≃g graph260 where
  toEquiv := (finSuccEquiv' (5 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle153_260 :
    (61 : Fin 90) ∈ ring153 ∧ table153.map.edge 61 = 60 ∧
      IsCyclicChain (fun x y => y = table153.map.node x) [60, 59, 62] ∧
      [60, 59, 62].map vertex153 = [4, 16, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks153_260 : ∀ x y : Option (Fin 20),
    lifted marked153 x y ↔ marked260 (insertion153_260 x) (insertion153_260 y) := by
  decide +kernel

def tail153_260 : List (Fin 20) := [3, 2, 1, 0, 11, 10, 9, 8, 7, 6]

theorem lower153_260 : boundary153.reverse.rotate 6 =
    5 :: 4 :: tail153_260 := by decide +kernel

theorem upper153_260 :
    ((BoundaryTriangleRepair.ports (5 : Fin 20) 4 tail153_260).map
      insertion153_260).rotate 7 = boundary260.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend153_260
    (repair : RepairsContract graph260 marked260 boundary260.reverse) :
    RepairsContract graph153 marked153 boundary153.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower153_260]
  apply descent graph153 marked153 5 4 16 tail153_260
    (by decide +kernel) (by decide +kernel)
  exact transport insertion153_260 (lifted marked153) marked260 marks153_260
    _ _ 7 upper153_260 repair


def insertion178_281 : (subdivide graph178 5 4 17) ≃g graph281 where
  toEquiv := (finSuccEquiv' (5 : Fin 22)).symm
  map_rel_iff' := by decide +kernel

theorem triangle178_281 :
    (42 : Fin 94) ∈ ring178 ∧ table178.map.edge 42 = 43 ∧
      IsCyclicChain (fun x y => y = table178.map.node x) [43, 51, 44] ∧
      [43, 51, 44].map vertex178 = [4, 17, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks178_281 : ∀ x y : Option (Fin 21),
    lifted marked178 x y ↔ marked281 (insertion178_281 x) (insertion178_281 y) := by
  decide +kernel

def tail178_281 : List (Fin 21) := [3, 2, 1, 0, 12, 11, 10, 9, 8, 7, 6]

theorem lower178_281 : boundary178.reverse.rotate 8 =
    5 :: 4 :: tail178_281 := by decide +kernel

theorem upper178_281 :
    ((BoundaryTriangleRepair.ports (5 : Fin 21) 4 tail178_281).map
      insertion178_281).rotate 6 = boundary281.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend178_281
    (repair : RepairsContract graph281 marked281 boundary281.reverse) :
    RepairsContract graph178 marked178 boundary178.reverse := by
  apply rotate_back _ _ _ 8
  rw [lower178_281]
  apply descent graph178 marked178 5 4 17 tail178_281
    (by decide +kernel) (by decide +kernel)
  exact transport insertion178_281 (lifted marked178) marked281 marks178_281
    _ _ 6 upper178_281 repair


def insertion245_260 : (subdivide graph245 1 0 17) ≃g graph260 where
  toEquiv := (finSuccEquiv' (1 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle245_260 :
    (53 : Fin 90) ∈ ring245 ∧ table245.map.edge 53 = 52 ∧
      IsCyclicChain (fun x y => y = table245.map.node x) [52, 51, 54] ∧
      [52, 51, 54].map vertex245 = [0, 17, 1] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks245_260 : ∀ x y : Option (Fin 20),
    lifted marked245 x y ↔ marked260 (insertion245_260 x) (insertion245_260 y) := by
  decide +kernel

def tail245_260 : List (Fin 20) := [11, 10, 9, 8, 7, 6, 5, 4, 3, 2]

theorem lower245_260 : boundary245.reverse.rotate 10 =
    1 :: 0 :: tail245_260 := by decide +kernel

theorem upper245_260 :
    ((BoundaryTriangleRepair.ports (1 : Fin 20) 0 tail245_260).map
      insertion245_260).rotate 3 = boundary260.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend245_260
    (repair : RepairsContract graph260 marked260 boundary260.reverse) :
    RepairsContract graph245 marked245 boundary245.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower245_260]
  apply descent graph245 marked245 1 0 17 tail245_260
    (by decide +kernel) (by decide +kernel)
  exact transport insertion245_260 (lifted marked245) marked260 marks245_260
    _ _ 3 upper245_260 repair


def insertion252_281 : (subdivide graph252 1 0 18) ≃g graph281 where
  toEquiv := (finSuccEquiv' (1 : Fin 22)).symm
  map_rel_iff' := by decide +kernel

theorem triangle252_281 :
    (56 : Fin 94) ∈ ring252 ∧ table252.map.edge 56 = 57 ∧
      IsCyclicChain (fun x y => y = table252.map.node x) [57, 67, 58] ∧
      [57, 67, 58].map vertex252 = [0, 18, 1] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks252_281 : ∀ x y : Option (Fin 21),
    lifted marked252 x y ↔ marked281 (insertion252_281 x) (insertion252_281 y) := by
  decide +kernel

def tail252_281 : List (Fin 21) := [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2]

theorem lower252_281 : boundary252.reverse.rotate 12 =
    1 :: 0 :: tail252_281 := by decide +kernel

theorem upper252_281 :
    ((BoundaryTriangleRepair.ports (1 : Fin 21) 0 tail252_281).map
      insertion252_281).rotate 2 = boundary281.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend252_281
    (repair : RepairsContract graph281 marked281 boundary281.reverse) :
    RepairsContract graph252 marked252 boundary252.reverse := by
  apply rotate_back _ _ _ 12
  rw [lower252_281]
  apply descent graph252 marked252 1 0 18 tail252_281
    (by decide +kernel) (by decide +kernel)
  exact transport insertion252_281 (lifted marked252) marked281 marks252_281
    _ _ 2 upper252_281 repair


def insertion432_467 : (subdivide graph432 1 0 17) ≃g graph467 where
  toEquiv := (finSuccEquiv' (1 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle432_467 :
    (53 : Fin 90) ∈ ring432 ∧ table432.map.edge 53 = 52 ∧
      IsCyclicChain (fun x y => y = table432.map.node x) [52, 51, 54] ∧
      [52, 51, 54].map vertex432 = [0, 17, 1] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks432_467 : ∀ x y : Option (Fin 20),
    lifted marked432 x y ↔ marked467 (insertion432_467 x) (insertion432_467 y) := by
  decide +kernel

def tail432_467 : List (Fin 20) := [11, 10, 9, 8, 7, 6, 5, 4, 3, 2]

theorem lower432_467 : boundary432.reverse.rotate 11 =
    1 :: 0 :: tail432_467 := by decide +kernel

theorem upper432_467 :
    ((BoundaryTriangleRepair.ports (1 : Fin 20) 0 tail432_467).map
      insertion432_467).rotate 2 = boundary467.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend432_467
    (repair : RepairsContract graph467 marked467 boundary467.reverse) :
    RepairsContract graph432 marked432 boundary432.reverse := by
  apply rotate_back _ _ _ 11
  rw [lower432_467]
  apply descent graph432 marked432 1 0 17 tail432_467
    (by decide +kernel) (by decide +kernel)
  exact transport insertion432_467 (lifted marked432) marked467 marks432_467
    _ _ 2 upper432_467 repair


def insertion434_469 : (subdivide graph434 0 1 17) ≃g graph469 where
  toEquiv := (finSuccEquiv' (1 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle434_469 :
    (42 : Fin 90) ∈ ring434 ∧ table434.map.edge 42 = 43 ∧
      IsCyclicChain (fun x y => y = table434.map.node x) [43, 51, 44] ∧
      [43, 51, 44].map vertex434 = [1, 17, 0] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks434_469 : ∀ x y : Option (Fin 20),
    lifted marked434 x y ↔ marked469 (insertion434_469 x) (insertion434_469 y) := by
  decide +kernel

def tail434_469 : List (Fin 20) := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

theorem lower434_469 : boundary434.reverse.rotate 2 =
    0 :: 1 :: tail434_469 := by decide +kernel

theorem upper434_469 :
    ((BoundaryTriangleRepair.ports (0 : Fin 20) 1 tail434_469).map
      insertion434_469).rotate 11 = boundary469.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend434_469
    (repair : RepairsContract graph469 marked469 boundary469.reverse) :
    RepairsContract graph434 marked434 boundary434.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower434_469]
  apply descent graph434 marked434 0 1 17 tail434_469
    (by decide +kernel) (by decide +kernel)
  exact transport insertion434_469 (lifted marked434) marked469 marks434_469
    _ _ 11 upper434_469 repair


theorem base260 : CfReducible selected260 := by
  change CfReducible cf260
  exact Bulk.Hyb259.reducible 259 (by decide) (by decide)

theorem repair260 : RepairsContract graph260 marked260 boundary260.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base260.coclosure et ((source260 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace260 es).mp hs,ho⟩


theorem base281 : CfReducible selected281 := by
  change CfReducible cf281
  exact Bulk.Hyb280.reducible 280 (by decide) (by decide)

theorem repair281 : RepairsContract graph281 marked281 boundary281.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base281.coclosure et ((source281 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace281 es).mp hs,ho⟩


theorem base467 : CfReducible selected467 := by
  change CfReducible cf467
  exact Bulk.Cfg466.reducible 466 (by decide) (by decide)

theorem repair467 : RepairsContract graph467 marked467 boundary467.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base467.coclosure et ((source467 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace467 es).mp hs,ho⟩


theorem base469 : CfReducible selected469 := by
  change CfReducible cf469
  exact Bulk.Cfg468.reducible 468 (by decide) (by decide)

theorem repair469 : RepairsContract graph469 marked469 boundary469.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base469.coclosure et ((source469 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace469 es).mp hs,ho⟩


theorem repair153 : RepairsContract graph153 marked153 boundary153.reverse :=
  descend153_260 repair260

theorem reducible153 : CfReducible selected153 := by
  refine ⟨valid153,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair153 et ((source153 et).mp ht) outside closed start
  exact ⟨es,(ringTrace153 es).mpr hs,ho⟩


theorem repair178 : RepairsContract graph178 marked178 boundary178.reverse :=
  descend178_281 repair281

theorem reducible178 : CfReducible selected178 := by
  refine ⟨valid178,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair178 et ((source178 et).mp ht) outside closed start
  exact ⟨es,(ringTrace178 es).mpr hs,ho⟩


theorem repair245 : RepairsContract graph245 marked245 boundary245.reverse :=
  descend245_260 repair260

theorem reducible245 : CfReducible selected245 := by
  refine ⟨valid245,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair245 et ((source245 et).mp ht) outside closed start
  exact ⟨es,(ringTrace245 es).mpr hs,ho⟩


theorem repair252 : RepairsContract graph252 marked252 boundary252.reverse :=
  descend252_281 repair281

theorem reducible252 : CfReducible selected252 := by
  refine ⟨valid252,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair252 et ((source252 et).mp ht) outside closed start
  exact ⟨es,(ringTrace252 es).mpr hs,ho⟩


theorem repair432 : RepairsContract graph432 marked432 boundary432.reverse :=
  descend432_467 repair467

theorem reducible432 : CfReducible selected432 := by
  refine ⟨valid432,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair432 et ((source432 et).mp ht) outside closed start
  exact ⟨es,(ringTrace432 es).mpr hs,ho⟩


theorem repair434 : RepairsContract graph434 marked434 boundary434.reverse :=
  descend434_469 repair469

theorem reducible434 : CfReducible selected434 := by
  refine ⟨valid434,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair434 et ((source434 et).mp ht) outside closed start
  exact ⟨es,(ringTrace434 es).mpr hs,ho⟩


end FourColor.SkeletonFourthRepair
