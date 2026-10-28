import MettapediaFourColor.SkeletonGeneratorInputs
import MettapediaFourColor.SkeletonDegreeRepair
import MettapediaFourColor.ConfigurationContractRepair
import FourColor.Bulk.Cfg.Grp13_00
import FourColor.Bulk.Cfg.Grp13_03
import FourColor.Bulk.Cfg.Grp13_06
import FourColor.Bulk.Cfg.Hyb377
import FourColor.Bulk.Cfg.Hyb444
import FourColor.Bulk.Cfg.Grp13_11
import FourColor.Bulk.Cfg.Hyb455

/-!
# Shared native contraction repairs inside one skeleton

Each lower member is obtained from a retained reference member by deleting
one actual boundary triangle. Selected edges include all contracted exterior
attachments, not only internal edges. One complete assignment, ordered ring
and common exterior are retained at every descent.

This applies the same graph-operation law; it does not assume numerical
degree monotonicity or classify arbitrary attachments by interior shape.
-/

namespace FourColor.SkeletonGeneratorRepair

open Color SkeletonGeneratorInputs SkeletonDegreeInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked022 (x y : Fin 20) : Prop := (x=12 ∧ y=17) ∨ (x=17 ∧ y=12)
instance (x y) : Decidable (marked022 x y) := by unfold marked022; infer_instance

theorem marks022 : ∀ d : Fin 90,
    marked022 (vertex022 d) (vertex022 (table022.map.edge d)) ↔
      d ∈ table022.map.insertE darts022 := by decide +kernel

theorem source022 (et : List Color) :
    (cfmap selected022).map.CcRingTrace (cfcontract selected022)
      (cfring selected022).reverse et ↔
      ContractTrace graph022 marked022 boundary022.reverse et := by
  rw [contractTrace022]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces022 marked022 darts022
      marks022).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces022 marked022 darts022
      marks022 k,hk⟩


def marked081 (x y : Fin 20) : Prop := (x=12 ∧ y=17) ∨ (x=17 ∧ y=12)
instance (x y) : Decidable (marked081 x y) := by unfold marked081; infer_instance

theorem marks081 : ∀ d : Fin 90,
    marked081 (vertex081 d) (vertex081 (table081.map.edge d)) ↔
      d ∈ table081.map.insertE darts081 := by decide +kernel

theorem source081 (et : List Color) :
    (cfmap selected081).map.CcRingTrace (cfcontract selected081)
      (cfring selected081).reverse et ↔
      ContractTrace graph081 marked081 boundary081.reverse et := by
  rw [contractTrace081]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces081 marked081 darts081
      marks081).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces081 marked081 darts081
      marks081 k,hk⟩


def marked096 (x y : Fin 21) : Prop := (x=13 ∧ y=18) ∨ (x=18 ∧ y=13)
instance (x y) : Decidable (marked096 x y) := by unfold marked096; infer_instance

theorem marks096 : ∀ d : Fin 94,
    marked096 (vertex096 d) (vertex096 (table096.map.edge d)) ↔
      d ∈ table096.map.insertE darts096 := by decide +kernel

theorem source096 (et : List Color) :
    (cfmap selected096).map.CcRingTrace (cfcontract selected096)
      (cfring selected096).reverse et ↔
      ContractTrace graph096 marked096 boundary096.reverse et := by
  rw [contractTrace096]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces096 marked096 darts096
      marks096).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces096 marked096 darts096
      marks096 k,hk⟩


def marked147 (x y : Fin 20) : Prop :=
  (x=0 ∧ y=17) ∨
  (x=17 ∧ y=0) ∨
  (x=12 ∧ y=15) ∨
  (x=15 ∧ y=12) ∨
  (x=16 ∧ y=17) ∨
  (x=17 ∧ y=16)
instance (x y) : Decidable (marked147 x y) := by unfold marked147; infer_instance

theorem marks147 : ∀ d : Fin 90,
    marked147 (vertex147 d) (vertex147 (table147.map.edge d)) ↔
      d ∈ table147.map.insertE darts147 := by decide +kernel

theorem source147 (et : List Color) :
    (cfmap selected147).map.CcRingTrace (cfcontract selected147)
      (cfring selected147).reverse et ↔
      ContractTrace graph147 marked147 boundary147.reverse et := by
  rw [contractTrace147]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces147 marked147 darts147
      marks147).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces147 marked147 darts147
      marks147 k,hk⟩


def marked149 (x y : Fin 20) : Prop := (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked149 x y) := by unfold marked149; infer_instance

theorem marks149 : ∀ d : Fin 90,
    marked149 (vertex149 d) (vertex149 (table149.map.edge d)) ↔
      d ∈ table149.map.insertE darts149 := by decide +kernel

theorem source149 (et : List Color) :
    (cfmap selected149).map.CcRingTrace (cfcontract selected149)
      (cfring selected149).reverse et ↔
      ContractTrace graph149 marked149 boundary149.reverse et := by
  rw [contractTrace149]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces149 marked149 darts149
      marks149).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces149 marked149 darts149
      marks149 k,hk⟩


def marked187 (x y : Fin 21) : Prop :=
  (x=0 ∧ y=18) ∨
  (x=18 ∧ y=0) ∨
  (x=13 ∧ y=16) ∨
  (x=16 ∧ y=13) ∨
  (x=17 ∧ y=18) ∨
  (x=18 ∧ y=17)
instance (x y) : Decidable (marked187 x y) := by unfold marked187; infer_instance

theorem marks187 : ∀ d : Fin 94,
    marked187 (vertex187 d) (vertex187 (table187.map.edge d)) ↔
      d ∈ table187.map.insertE darts187 := by decide +kernel

theorem source187 (et : List Color) :
    (cfmap selected187).map.CcRingTrace (cfcontract selected187)
      (cfring selected187).reverse et ↔
      ContractTrace graph187 marked187 boundary187.reverse et := by
  rw [contractTrace187]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces187 marked187 darts187
      marks187).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces187 marked187 darts187
      marks187 k,hk⟩


def marked188 (x y : Fin 21) : Prop := (x=13 ∧ y=16) ∨ (x=16 ∧ y=13)
instance (x y) : Decidable (marked188 x y) := by unfold marked188; infer_instance

theorem marks188 : ∀ d : Fin 94,
    marked188 (vertex188 d) (vertex188 (table188.map.edge d)) ↔
      d ∈ table188.map.insertE darts188 := by decide +kernel

theorem source188 (et : List Color) :
    (cfmap selected188).map.CcRingTrace (cfcontract selected188)
      (cfring selected188).reverse et ↔
      ContractTrace graph188 marked188 boundary188.reverse et := by
  rw [contractTrace188]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces188 marked188 darts188
      marks188).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces188 marked188 darts188
      marks188 k,hk⟩


def marked244 (x y : Fin 20) : Prop :=
  (x=5 ∧ y=16) ∨
  (x=16 ∧ y=5) ∨
  (x=7 ∧ y=16) ∨
  (x=16 ∧ y=7) ∨
  (x=16 ∧ y=17) ∨
  (x=17 ∧ y=16)
instance (x y) : Decidable (marked244 x y) := by unfold marked244; infer_instance

theorem marks244 : ∀ d : Fin 90,
    marked244 (vertex244 d) (vertex244 (table244.map.edge d)) ↔
      d ∈ table244.map.insertE darts244 := by decide +kernel

theorem source244 (et : List Color) :
    (cfmap selected244).map.CcRingTrace (cfcontract selected244)
      (cfring selected244).reverse et ↔
      ContractTrace graph244 marked244 boundary244.reverse et := by
  rw [contractTrace244]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces244 marked244 darts244
      marks244).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces244 marked244 darts244
      marks244 k,hk⟩


def marked254 (x y : Fin 21) : Prop :=
  (x=6 ∧ y=17) ∨
  (x=17 ∧ y=6) ∨
  (x=8 ∧ y=17) ∨
  (x=17 ∧ y=8) ∨
  (x=17 ∧ y=18) ∨
  (x=18 ∧ y=17)
instance (x y) : Decidable (marked254 x y) := by unfold marked254; infer_instance

theorem marks254 : ∀ d : Fin 94,
    marked254 (vertex254 d) (vertex254 (table254.map.edge d)) ↔
      d ∈ table254.map.insertE darts254 := by decide +kernel

theorem source254 (et : List Color) :
    (cfmap selected254).map.CcRingTrace (cfcontract selected254)
      (cfring selected254).reverse et ↔
      ContractTrace graph254 marked254 boundary254.reverse et := by
  rw [contractTrace254]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces254 marked254 darts254
      marks254).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces254 marked254 darts254
      marks254 k,hk⟩


def marked361 (x y : Fin 20) : Prop := (x=15 ∧ y=16) ∨ (x=16 ∧ y=15)
instance (x y) : Decidable (marked361 x y) := by unfold marked361; infer_instance

theorem marks361 : ∀ d : Fin 90,
    marked361 (vertex361 d) (vertex361 (table361.map.edge d)) ↔
      d ∈ table361.map.insertE darts361 := by decide +kernel

theorem source361 (et : List Color) :
    (cfmap selected361).map.CcRingTrace (cfcontract selected361)
      (cfring selected361).reverse et ↔
      ContractTrace graph361 marked361 boundary361.reverse et := by
  rw [contractTrace361]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces361 marked361 darts361
      marks361).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces361 marked361 darts361
      marks361 k,hk⟩


def marked378 (x y : Fin 21) : Prop := (x=16 ∧ y=17) ∨ (x=17 ∧ y=16)
instance (x y) : Decidable (marked378 x y) := by unfold marked378; infer_instance

theorem marks378 : ∀ d : Fin 94,
    marked378 (vertex378 d) (vertex378 (table378.map.edge d)) ↔
      d ∈ table378.map.insertE darts378 := by decide +kernel

theorem source378 (et : List Color) :
    (cfmap selected378).map.CcRingTrace (cfcontract selected378)
      (cfring selected378).reverse et ↔
      ContractTrace graph378 marked378 boundary378.reverse et := by
  rw [contractTrace378]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces378 marked378 darts378
      marks378).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces378 marked378 darts378
      marks378 k,hk⟩


def marked414 (x y : Fin 20) : Prop := (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked414 x y) := by unfold marked414; infer_instance

theorem marks414 : ∀ d : Fin 90,
    marked414 (vertex414 d) (vertex414 (table414.map.edge d)) ↔
      d ∈ table414.map.insertE darts414 := by decide +kernel

theorem source414 (et : List Color) :
    (cfmap selected414).map.CcRingTrace (cfcontract selected414)
      (cfring selected414).reverse et ↔
      ContractTrace graph414 marked414 boundary414.reverse et := by
  rw [contractTrace414]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces414 marked414 darts414
      marks414).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces414 marked414 darts414
      marks414 k,hk⟩


def marked416 (x y : Fin 20) : Prop := (x=16 ∧ y=18) ∨ (x=18 ∧ y=16)
instance (x y) : Decidable (marked416 x y) := by unfold marked416; infer_instance

theorem marks416 : ∀ d : Fin 90,
    marked416 (vertex416 d) (vertex416 (table416.map.edge d)) ↔
      d ∈ table416.map.insertE darts416 := by decide +kernel

theorem source416 (et : List Color) :
    (cfmap selected416).map.CcRingTrace (cfcontract selected416)
      (cfring selected416).reverse et ↔
      ContractTrace graph416 marked416 boundary416.reverse et := by
  rw [contractTrace416]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces416 marked416 darts416
      marks416).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces416 marked416 darts416
      marks416 k,hk⟩


def marked430 (x y : Fin 20) : Prop := (x=12 ∧ y=16) ∨ (x=16 ∧ y=12)
instance (x y) : Decidable (marked430 x y) := by unfold marked430; infer_instance

theorem marks430 : ∀ d : Fin 90,
    marked430 (vertex430 d) (vertex430 (table430.map.edge d)) ↔
      d ∈ table430.map.insertE darts430 := by decide +kernel

theorem source430 (et : List Color) :
    (cfmap selected430).map.CcRingTrace (cfcontract selected430)
      (cfring selected430).reverse et ↔
      ContractTrace graph430 marked430 boundary430.reverse et := by
  rw [contractTrace430]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces430 marked430 darts430
      marks430).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces430 marked430 darts430
      marks430 k,hk⟩


def marked445 (x y : Fin 21) : Prop := (x=17 ∧ y=19) ∨ (x=19 ∧ y=17)
instance (x y) : Decidable (marked445 x y) := by unfold marked445; infer_instance

theorem marks445 : ∀ d : Fin 94,
    marked445 (vertex445 d) (vertex445 (table445.map.edge d)) ↔
      d ∈ table445.map.insertE darts445 := by decide +kernel

theorem source445 (et : List Color) :
    (cfmap selected445).map.CcRingTrace (cfcontract selected445)
      (cfring selected445).reverse et ↔
      ContractTrace graph445 marked445 boundary445.reverse et := by
  rw [contractTrace445]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces445 marked445 darts445
      marks445).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces445 marked445 darts445
      marks445 k,hk⟩


def marked455 (x y : Fin 21) : Prop := (x=13 ∧ y=16) ∨ (x=16 ∧ y=13)
instance (x y) : Decidable (marked455 x y) := by unfold marked455; infer_instance

theorem marks455 : ∀ d : Fin 94,
    marked455 (vertex455 d) (vertex455 (table455.map.edge d)) ↔
      d ∈ table455.map.insertE darts455 := by decide +kernel

theorem source455 (et : List Color) :
    (cfmap selected455).map.CcRingTrace (cfcontract selected455)
      (cfring selected455).reverse et ↔
      ContractTrace graph455 marked455 boundary455.reverse et := by
  rw [contractTrace455]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces455 marked455 darts455
      marks455).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces455 marked455 darts455
      marks455 k,hk⟩


def marked456 (x y : Fin 21) : Prop := (x=13 ∧ y=17) ∨ (x=17 ∧ y=13)
instance (x y) : Decidable (marked456 x y) := by unfold marked456; infer_instance

theorem marks456 : ∀ d : Fin 94,
    marked456 (vertex456 d) (vertex456 (table456.map.edge d)) ↔
      d ∈ table456.map.insertE darts456 := by decide +kernel

theorem source456 (et : List Color) :
    (cfmap selected456).map.CcRingTrace (cfcontract selected456)
      (cfring selected456).reverse et ↔
      ContractTrace graph456 marked456 boundary456.reverse et := by
  rw [contractTrace456]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces456 marked456 darts456
      marks456).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces456 marked456 darts456
      marks456 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def insertion022_095 : (subdivide graph022 5 6 16) ≃g graph095 where
  toEquiv := (finSuccEquiv' (6 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle022_095 :
    (37 : Fin 90) ∈ ring022 ∧ table022.map.edge 37 = 36 ∧
      IsCyclicChain (fun x y => y = table022.map.node x) [36, 35, 38] ∧
      [36, 35, 38].map vertex022 = [6, 16, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks022_095 : ∀ x y : Option (Fin 20),
    lifted marked022 x y ↔
      SkeletonDegreeRepair.marked095 (insertion022_095 x) (insertion022_095 y) := by
  decide +kernel

def tail022_095 : List (Fin 20) := [7, 8, 9, 10, 11, 0, 1, 2, 3, 4]

theorem lower022_095 : boundary022.reverse.rotate 7 =
    5 :: 6 :: tail022_095 := by decide +kernel

theorem upper022_095 :
    ((BoundaryTriangleRepair.ports (5 : Fin 20) 6 tail022_095).map
      insertion022_095).rotate 6 = boundary095.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend022_095
    (repair : RepairsContract graph095 SkeletonDegreeRepair.marked095 boundary095.reverse) :
    RepairsContract graph022 marked022 boundary022.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower022_095]
  apply descent graph022 marked022 5 6 16 tail022_095
    (by decide +kernel) (by decide +kernel)
  exact transport insertion022_095 (lifted marked022) SkeletonDegreeRepair.marked095 marks022_095
    _ _ 6 upper022_095 repair


def insertion081_096 : (subdivide graph081 5 4 18) ≃g graph096 where
  toEquiv := (finSuccEquiv' (5 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle081_096 :
    (38 : Fin 90) ∈ ring081 ∧ table081.map.edge 38 = 39 ∧
      IsCyclicChain (fun x y => y = table081.map.node x) [39, 47, 40] ∧
      [39, 47, 40].map vertex081 = [4, 18, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks081_096 : ∀ x y : Option (Fin 20),
    lifted marked081 x y ↔ marked096 (insertion081_096 x) (insertion081_096 y) := by
  decide +kernel

def tail081_096 : List (Fin 20) := [3, 2, 1, 0, 11, 10, 9, 8, 7, 6]

theorem lower081_096 : boundary081.reverse.rotate 7 =
    5 :: 4 :: tail081_096 := by decide +kernel

theorem upper081_096 :
    ((BoundaryTriangleRepair.ports (5 : Fin 20) 4 tail081_096).map
      insertion081_096).rotate 6 = boundary096.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend081_096
    (repair : RepairsContract graph096 marked096 boundary096.reverse) :
    RepairsContract graph081 marked081 boundary081.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower081_096]
  apply descent graph081 marked081 5 4 18 tail081_096
    (by decide +kernel) (by decide +kernel)
  exact transport insertion081_096 (lifted marked081) marked096 marks081_096
    _ _ 6 upper081_096 repair


def insertion147_187 : (subdivide graph147 9 8 14) ≃g graph187 where
  toEquiv := (finSuccEquiv' (9 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle147_187 :
    (12 : Fin 90) ∈ ring147 ∧ table147.map.edge 12 = 13 ∧
      IsCyclicChain (fun x y => y = table147.map.node x) [13, 23, 14] ∧
      [13, 23, 14].map vertex147 = [8, 14, 9] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks147_187 : ∀ x y : Option (Fin 20),
    lifted marked147 x y ↔ marked187 (insertion147_187 x) (insertion147_187 y) := by
  decide +kernel

def tail147_187 : List (Fin 20) := [7, 6, 5, 4, 3, 2, 1, 0, 11, 10]

theorem lower147_187 : boundary147.reverse.rotate 2 =
    9 :: 8 :: tail147_187 := by decide +kernel

theorem upper147_187 :
    ((BoundaryTriangleRepair.ports (9 : Fin 20) 8 tail147_187).map
      insertion147_187).rotate 11 = boundary187.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend147_187
    (repair : RepairsContract graph187 marked187 boundary187.reverse) :
    RepairsContract graph147 marked147 boundary147.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower147_187]
  apply descent graph147 marked147 9 8 14 tail147_187
    (by decide +kernel) (by decide +kernel)
  exact transport insertion147_187 (lifted marked147) marked187 marks147_187
    _ _ 11 upper147_187 repair


def insertion149_188 : (subdivide graph149 6 7 15) ≃g graph188 where
  toEquiv := (finSuccEquiv' (7 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle149_188 :
    (43 : Fin 90) ∈ ring149 ∧ table149.map.edge 43 = 42 ∧
      IsCyclicChain (fun x y => y = table149.map.node x) [42, 41, 44] ∧
      [42, 41, 44].map vertex149 = [7, 15, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks149_188 : ∀ x y : Option (Fin 20),
    lifted marked149 x y ↔ marked188 (insertion149_188 x) (insertion149_188 y) := by
  decide +kernel

def tail149_188 : List (Fin 20) := [8, 9, 10, 11, 0, 1, 2, 3, 4, 5]

theorem lower149_188 : boundary149.reverse.rotate 9 =
    6 :: 7 :: tail149_188 := by decide +kernel

theorem upper149_188 :
    ((BoundaryTriangleRepair.ports (6 : Fin 20) 7 tail149_188).map
      insertion149_188).rotate 4 = boundary188.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend149_188
    (repair : RepairsContract graph188 marked188 boundary188.reverse) :
    RepairsContract graph149 marked149 boundary149.reverse := by
  apply rotate_back _ _ _ 9
  rw [lower149_188]
  apply descent graph149 marked149 6 7 15 tail149_188
    (by decide +kernel) (by decide +kernel)
  exact transport insertion149_188 (lifted marked149) marked188 marks149_188
    _ _ 4 upper149_188 repair


def insertion244_254 : (subdivide graph244 5 4 18) ≃g graph254 where
  toEquiv := (finSuccEquiv' (5 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle244_254 :
    (50 : Fin 90) ∈ ring244 ∧ table244.map.edge 50 = 51 ∧
      IsCyclicChain (fun x y => y = table244.map.node x) [51, 59, 52] ∧
      [51, 59, 52].map vertex244 = [4, 18, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks244_254 : ∀ x y : Option (Fin 20),
    lifted marked244 x y ↔ marked254 (insertion244_254 x) (insertion244_254 y) := by
  decide +kernel

def tail244_254 : List (Fin 20) := [3, 2, 1, 0, 11, 10, 9, 8, 7, 6]

theorem lower244_254 : boundary244.reverse.rotate 6 =
    5 :: 4 :: tail244_254 := by decide +kernel

theorem upper244_254 :
    ((BoundaryTriangleRepair.ports (5 : Fin 20) 4 tail244_254).map
      insertion244_254).rotate 7 = boundary254.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend244_254
    (repair : RepairsContract graph254 marked254 boundary254.reverse) :
    RepairsContract graph244 marked244 boundary244.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower244_254]
  apply descent graph244 marked244 5 4 18 tail244_254
    (by decide +kernel) (by decide +kernel)
  exact transport insertion244_254 (lifted marked244) marked254 marks244_254
    _ _ 7 upper244_254 repair


def insertion361_378 : (subdivide graph361 7 6 15) ≃g graph378 where
  toEquiv := (finSuccEquiv' (7 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle361_378 :
    (28 : Fin 90) ∈ ring361 ∧ table361.map.edge 28 = 29 ∧
      IsCyclicChain (fun x y => y = table361.map.node x) [29, 39, 30] ∧
      [29, 39, 30].map vertex361 = [6, 15, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks361_378 : ∀ x y : Option (Fin 20),
    lifted marked361 x y ↔ marked378 (insertion361_378 x) (insertion361_378 y) := by
  decide +kernel

def tail361_378 : List (Fin 20) := [5, 4, 3, 2, 1, 0, 11, 10, 9, 8]

theorem lower361_378 : boundary361.reverse.rotate 5 =
    7 :: 6 :: tail361_378 := by decide +kernel

theorem upper361_378 :
    ((BoundaryTriangleRepair.ports (7 : Fin 20) 6 tail361_378).map
      insertion361_378).rotate 8 = boundary378.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend361_378
    (repair : RepairsContract graph378 marked378 boundary378.reverse) :
    RepairsContract graph361 marked361 boundary361.reverse := by
  apply rotate_back _ _ _ 5
  rw [lower361_378]
  apply descent graph361 marked361 7 6 15 tail361_378
    (by decide +kernel) (by decide +kernel)
  exact transport insertion361_378 (lifted marked361) marked378 marks361_378
    _ _ 8 upper361_378 repair


def insertion414_455 : (subdivide graph414 7 8 14) ≃g graph455 where
  toEquiv := (finSuccEquiv' (8 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle414_455 :
    (27 : Fin 90) ∈ ring414 ∧ table414.map.edge 27 = 26 ∧
      IsCyclicChain (fun x y => y = table414.map.node x) [26, 25, 28] ∧
      [26, 25, 28].map vertex414 = [8, 14, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks414_455 : ∀ x y : Option (Fin 20),
    lifted marked414 x y ↔ marked455 (insertion414_455 x) (insertion414_455 y) := by
  decide +kernel

def tail414_455 : List (Fin 20) := [9, 10, 11, 0, 1, 2, 3, 4, 5, 6]

theorem lower414_455 : boundary414.reverse.rotate 9 =
    7 :: 8 :: tail414_455 := by decide +kernel

theorem upper414_455 :
    ((BoundaryTriangleRepair.ports (7 : Fin 20) 8 tail414_455).map
      insertion414_455).rotate 4 = boundary455.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend414_455
    (repair : RepairsContract graph455 marked455 boundary455.reverse) :
    RepairsContract graph414 marked414 boundary414.reverse := by
  apply rotate_back _ _ _ 9
  rw [lower414_455]
  apply descent graph414 marked414 7 8 14 tail414_455
    (by decide +kernel) (by decide +kernel)
  exact transport insertion414_455 (lifted marked414) marked455 marks414_455
    _ _ 4 upper414_455 repair


def insertion416_445 : (subdivide graph416 5 4 18) ≃g graph445 where
  toEquiv := (finSuccEquiv' (5 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle416_445 :
    (50 : Fin 90) ∈ ring416 ∧ table416.map.edge 50 = 51 ∧
      IsCyclicChain (fun x y => y = table416.map.node x) [51, 59, 52] ∧
      [51, 59, 52].map vertex416 = [4, 18, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks416_445 : ∀ x y : Option (Fin 20),
    lifted marked416 x y ↔ marked445 (insertion416_445 x) (insertion416_445 y) := by
  decide +kernel

def tail416_445 : List (Fin 20) := [3, 2, 1, 0, 11, 10, 9, 8, 7, 6]

theorem lower416_445 : boundary416.reverse.rotate 7 =
    5 :: 4 :: tail416_445 := by decide +kernel

theorem upper416_445 :
    ((BoundaryTriangleRepair.ports (5 : Fin 20) 4 tail416_445).map
      insertion416_445).rotate 6 = boundary445.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend416_445
    (repair : RepairsContract graph445 marked445 boundary445.reverse) :
    RepairsContract graph416 marked416 boundary416.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower416_445]
  apply descent graph416 marked416 5 4 18 tail416_445
    (by decide +kernel) (by decide +kernel)
  exact transport insertion416_445 (lifted marked416) marked445 marks416_445
    _ _ 6 upper416_445 repair


def insertion430_456 : (subdivide graph430 5 4 18) ≃g graph456 where
  toEquiv := (finSuccEquiv' (5 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle430_456 :
    (65 : Fin 90) ∈ ring430 ∧ table430.map.edge 65 = 64 ∧
      IsCyclicChain (fun x y => y = table430.map.node x) [64, 63, 66] ∧
      [64, 63, 66].map vertex430 = [4, 18, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks430_456 : ∀ x y : Option (Fin 20),
    lifted marked430 x y ↔ marked456 (insertion430_456 x) (insertion430_456 y) := by
  decide +kernel

def tail430_456 : List (Fin 20) := [3, 2, 1, 0, 11, 10, 9, 8, 7, 6]

theorem lower430_456 : boundary430.reverse.rotate 7 =
    5 :: 4 :: tail430_456 := by decide +kernel

theorem upper430_456 :
    ((BoundaryTriangleRepair.ports (5 : Fin 20) 4 tail430_456).map
      insertion430_456).rotate 6 = boundary456.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend430_456
    (repair : RepairsContract graph456 marked456 boundary456.reverse) :
    RepairsContract graph430 marked430 boundary430.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower430_456]
  apply descent graph430 marked430 5 4 18 tail430_456
    (by decide +kernel) (by decide +kernel)
  exact transport insertion430_456 (lifted marked430) marked456 marks430_456
    _ _ 6 upper430_456 repair


theorem base096 : CfReducible selected096 := by
  change CfReducible cf096
  exact Bulk.Cfg095.reducible 95 (by decide) (by decide)

theorem repair096 : RepairsContract graph096 marked096 boundary096.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base096.coclosure et ((source096 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace096 es).mp hs,ho⟩


theorem base187 : CfReducible selected187 := by
  change CfReducible cf187
  exact Bulk.Cfg186.reducible 186 (by decide) (by decide)

theorem repair187 : RepairsContract graph187 marked187 boundary187.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base187.coclosure et ((source187 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace187 es).mp hs,ho⟩


theorem base188 : CfReducible selected188 := by
  change CfReducible cf188
  exact Bulk.Cfg187.reducible 187 (by decide) (by decide)

theorem repair188 : RepairsContract graph188 marked188 boundary188.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base188.coclosure et ((source188 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace188 es).mp hs,ho⟩


theorem base254 : CfReducible selected254 := by
  change CfReducible cf254
  exact Bulk.Cfg253.reducible 253 (by decide) (by decide)

theorem repair254 : RepairsContract graph254 marked254 boundary254.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base254.coclosure et ((source254 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace254 es).mp hs,ho⟩


theorem base378 : CfReducible selected378 := by
  change CfReducible cf378
  exact Bulk.Hyb377.reducible 377 (by decide) (by decide)

theorem repair378 : RepairsContract graph378 marked378 boundary378.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base378.coclosure et ((source378 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace378 es).mp hs,ho⟩


theorem base445 : CfReducible selected445 := by
  change CfReducible cf445
  exact Bulk.Hyb444.reducible 444 (by decide) (by decide)

theorem repair445 : RepairsContract graph445 marked445 boundary445.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base445.coclosure et ((source445 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace445 es).mp hs,ho⟩


theorem base455 : CfReducible selected455 := by
  change CfReducible cf455
  exact Bulk.Cfg454.reducible 454 (by decide) (by decide)

theorem repair455 : RepairsContract graph455 marked455 boundary455.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base455.coclosure et ((source455 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace455 es).mp hs,ho⟩


theorem base456 : CfReducible selected456 := by
  change CfReducible cf456
  exact Bulk.Hyb455.reducible 455 (by decide) (by decide)

theorem repair456 : RepairsContract graph456 marked456 boundary456.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base456.coclosure et ((source456 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace456 es).mp hs,ho⟩


theorem repair022 : RepairsContract graph022 marked022 boundary022.reverse :=
  descend022_095 SkeletonDegreeRepair.repair095

theorem reducible022 : CfReducible selected022 := by
  refine ⟨valid022,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair022 et ((source022 et).mp ht) outside closed start
  exact ⟨es,(ringTrace022 es).mpr hs,ho⟩


theorem repair081 : RepairsContract graph081 marked081 boundary081.reverse :=
  descend081_096 repair096

theorem reducible081 : CfReducible selected081 := by
  refine ⟨valid081,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair081 et ((source081 et).mp ht) outside closed start
  exact ⟨es,(ringTrace081 es).mpr hs,ho⟩


theorem repair147 : RepairsContract graph147 marked147 boundary147.reverse :=
  descend147_187 repair187

theorem reducible147 : CfReducible selected147 := by
  refine ⟨valid147,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair147 et ((source147 et).mp ht) outside closed start
  exact ⟨es,(ringTrace147 es).mpr hs,ho⟩


theorem repair149 : RepairsContract graph149 marked149 boundary149.reverse :=
  descend149_188 repair188

theorem reducible149 : CfReducible selected149 := by
  refine ⟨valid149,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair149 et ((source149 et).mp ht) outside closed start
  exact ⟨es,(ringTrace149 es).mpr hs,ho⟩


theorem repair244 : RepairsContract graph244 marked244 boundary244.reverse :=
  descend244_254 repair254

theorem reducible244 : CfReducible selected244 := by
  refine ⟨valid244,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair244 et ((source244 et).mp ht) outside closed start
  exact ⟨es,(ringTrace244 es).mpr hs,ho⟩


theorem repair361 : RepairsContract graph361 marked361 boundary361.reverse :=
  descend361_378 repair378

theorem reducible361 : CfReducible selected361 := by
  refine ⟨valid361,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair361 et ((source361 et).mp ht) outside closed start
  exact ⟨es,(ringTrace361 es).mpr hs,ho⟩


theorem repair414 : RepairsContract graph414 marked414 boundary414.reverse :=
  descend414_455 repair455

theorem reducible414 : CfReducible selected414 := by
  refine ⟨valid414,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair414 et ((source414 et).mp ht) outside closed start
  exact ⟨es,(ringTrace414 es).mpr hs,ho⟩


theorem repair416 : RepairsContract graph416 marked416 boundary416.reverse :=
  descend416_445 repair445

theorem reducible416 : CfReducible selected416 := by
  refine ⟨valid416,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair416 et ((source416 et).mp ht) outside closed start
  exact ⟨es,(ringTrace416 es).mpr hs,ho⟩


theorem repair430 : RepairsContract graph430 marked430 boundary430.reverse :=
  descend430_456 repair456

theorem reducible430 : CfReducible selected430 := by
  refine ⟨valid430,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair430 et ((source430 et).mp ht) outside closed start
  exact ⟨es,(ringTrace430 es).mpr hs,ho⟩


end FourColor.SkeletonGeneratorRepair
