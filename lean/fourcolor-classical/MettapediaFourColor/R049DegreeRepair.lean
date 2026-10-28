import MettapediaFourColor.R049DegreeInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Grp12_02
import FourColor.Bulk.Cfg.Hyb358
import FourColor.Bulk.Cfg.Hyb411

/-!
# Prescribed-degree sharing on the R049 embedded core

Five actual members inherit retained generator repairs by the same
boundary-triangle law. R049 and R125 also use exact joint boundary
reflection. One complete assignment, every selected edge and the ordered
interface are transported together through each operation.
-/

namespace FourColor.R049DegreeRepair

open Color R049DegreeInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked049 (x y : Fin 18) : Prop :=
  (x=11 ∧ y=14) ∨ (x=14 ∧ y=11)
instance (x y) : Decidable (marked049 x y) := by unfold marked049; infer_instance

theorem marks049 : ∀ d : Fin 80,
    marked049 (vertex049 d) (vertex049 (table049.map.edge d)) ↔
      d ∈ table049.map.insertE darts049 := by decide +kernel

theorem source049 (et : List Color) :
    (cfmap selected049).map.CcRingTrace (cfcontract selected049)
      (cfring selected049).reverse et ↔
      ContractTrace graph049 marked049 boundary049.reverse et := by
  rw [contractTrace049]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces049 marked049 darts049
      marks049).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces049 marked049 darts049
      marks049 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed049 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 18 =>
        graph049.Adj ⟨11 + i.val,by omega⟩ v)).card) = [6, 5, 6, 7, 6, 5, 5] := by
  decide +kernel

theorem interior049 : ∀ i : Fin 7,
    (⟨11 + i.val,by omega⟩ : Fin 18) ∉ boundary049 := by decide +kernel


def marked050 (x y : Fin 18) : Prop :=
  (x=11 ∧ y=14) ∨ (x=14 ∧ y=11)
instance (x y) : Decidable (marked050 x y) := by unfold marked050; infer_instance

theorem marks050 : ∀ d : Fin 80,
    marked050 (vertex050 d) (vertex050 (table050.map.edge d)) ↔
      d ∈ table050.map.insertE darts050 := by decide +kernel

theorem source050 (et : List Color) :
    (cfmap selected050).map.CcRingTrace (cfcontract selected050)
      (cfring selected050).reverse et ↔
      ContractTrace graph050 marked050 boundary050.reverse et := by
  rw [contractTrace050]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces050 marked050 darts050
      marks050).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces050 marked050 darts050
      marks050 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed050 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 18 =>
        graph050.Adj ⟨11 + i.val,by omega⟩ v)).card) = [6, 5, 6, 6, 7, 5, 5] := by
  decide +kernel

theorem interior050 : ∀ i : Fin 7,
    (⟨11 + i.val,by omega⟩ : Fin 18) ∉ boundary050 := by decide +kernel


def marked125 (x y : Fin 18) : Prop :=
  (x=11 ∧ y=14) ∨ (x=14 ∧ y=11)
instance (x y) : Decidable (marked125 x y) := by unfold marked125; infer_instance

theorem marks125 : ∀ d : Fin 80,
    marked125 (vertex125 d) (vertex125 (table125.map.edge d)) ↔
      d ∈ table125.map.insertE darts125 := by decide +kernel

theorem source125 (et : List Color) :
    (cfmap selected125).map.CcRingTrace (cfcontract selected125)
      (cfring selected125).reverse et ↔
      ContractTrace graph125 marked125 boundary125.reverse et := by
  rw [contractTrace125]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces125 marked125 darts125
      marks125).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces125 marked125 darts125
      marks125 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed125 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 18 =>
        graph125.Adj ⟨11 + i.val,by omega⟩ v)).card) = [7, 5, 6, 5, 7, 5, 5] := by
  decide +kernel

theorem interior125 : ∀ i : Fin 7,
    (⟨11 + i.val,by omega⟩ : Fin 18) ∉ boundary125 := by decide +kernel


def marked137 (x y : Fin 19) : Prop :=
  (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked137 x y) := by unfold marked137; infer_instance

theorem marks137 : ∀ d : Fin 84,
    marked137 (vertex137 d) (vertex137 (table137.map.edge d)) ↔
      d ∈ table137.map.insertE darts137 := by decide +kernel

theorem source137 (et : List Color) :
    (cfmap selected137).map.CcRingTrace (cfcontract selected137)
      (cfring selected137).reverse et ↔
      ContractTrace graph137 marked137 boundary137.reverse et := by
  rw [contractTrace137]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces137 marked137 darts137
      marks137).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces137 marked137 darts137
      marks137 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed137 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 19 =>
        graph137.Adj ⟨12 + i.val,by omega⟩ v)).card) = [6, 5, 6, 7, 7, 5, 5] := by
  decide +kernel

theorem interior137 : ∀ i : Fin 7,
    (⟨12 + i.val,by omega⟩ : Fin 19) ∉ boundary137 := by decide +kernel


def marked338 (x y : Fin 18) : Prop :=
  (x=13 ∧ y=14) ∨ (x=14 ∧ y=13)
instance (x y) : Decidable (marked338 x y) := by unfold marked338; infer_instance

theorem marks338 : ∀ d : Fin 80,
    marked338 (vertex338 d) (vertex338 (table338.map.edge d)) ↔
      d ∈ table338.map.insertE darts338 := by decide +kernel

theorem source338 (et : List Color) :
    (cfmap selected338).map.CcRingTrace (cfcontract selected338)
      (cfring selected338).reverse et ↔
      ContractTrace graph338 marked338 boundary338.reverse et := by
  rw [contractTrace338]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces338 marked338 darts338
      marks338).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces338 marked338 darts338
      marks338 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed338 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 18 =>
        graph338.Adj ⟨11 + i.val,by omega⟩ v)).card) = [8, 5, 5, 6, 6, 5, 5] := by
  decide +kernel

theorem interior338 : ∀ i : Fin 7,
    (⟨11 + i.val,by omega⟩ : Fin 18) ∉ boundary338 := by decide +kernel


def marked359 (x y : Fin 19) : Prop :=
  (x=14 ∧ y=15) ∨ (x=15 ∧ y=14)
instance (x y) : Decidable (marked359 x y) := by unfold marked359; infer_instance

theorem marks359 : ∀ d : Fin 84,
    marked359 (vertex359 d) (vertex359 (table359.map.edge d)) ↔
      d ∈ table359.map.insertE darts359 := by decide +kernel

theorem source359 (et : List Color) :
    (cfmap selected359).map.CcRingTrace (cfcontract selected359)
      (cfring selected359).reverse et ↔
      ContractTrace graph359 marked359 boundary359.reverse et := by
  rw [contractTrace359]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces359 marked359 darts359
      marks359).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces359 marked359 darts359
      marks359 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed359 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 19 =>
        graph359.Adj ⟨12 + i.val,by omega⟩ v)).card) = [8, 5, 6, 6, 6, 5, 5] := by
  decide +kernel

theorem interior359 : ∀ i : Fin 7,
    (⟨12 + i.val,by omega⟩ : Fin 19) ∉ boundary359 := by decide +kernel


def marked403 (x y : Fin 18) : Prop :=
  (x=11 ∧ y=14) ∨ (x=14 ∧ y=11)
instance (x y) : Decidable (marked403 x y) := by unfold marked403; infer_instance

theorem marks403 : ∀ d : Fin 80,
    marked403 (vertex403 d) (vertex403 (table403.map.edge d)) ↔
      d ∈ table403.map.insertE darts403 := by decide +kernel

theorem source403 (et : List Color) :
    (cfmap selected403).map.CcRingTrace (cfcontract selected403)
      (cfring selected403).reverse et ↔
      ContractTrace graph403 marked403 boundary403.reverse et := by
  rw [contractTrace403]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces403 marked403 darts403
      marks403).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces403 marked403 darts403
      marks403 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed403 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 18 =>
        graph403.Adj ⟨11 + i.val,by omega⟩ v)).card) = [8, 5, 5, 5, 7, 5, 5] := by
  decide +kernel

theorem interior403 : ∀ i : Fin 7,
    (⟨11 + i.val,by omega⟩ : Fin 18) ∉ boundary403 := by decide +kernel


def marked412 (x y : Fin 19) : Prop :=
  (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked412 x y) := by unfold marked412; infer_instance

theorem marks412 : ∀ d : Fin 84,
    marked412 (vertex412 d) (vertex412 (table412.map.edge d)) ↔
      d ∈ table412.map.insertE darts412 := by decide +kernel

theorem source412 (et : List Color) :
    (cfmap selected412).map.CcRingTrace (cfcontract selected412)
      (cfring selected412).reverse et ↔
      ContractTrace graph412 marked412 boundary412.reverse et := by
  rw [contractTrace412]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces412 marked412 darts412
      marks412).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces412 marked412 darts412
      marks412 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed412 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 19 =>
        graph412.Adj ⟨12 + i.val,by omega⟩ v)).card) = [8, 5, 6, 5, 7, 5, 5] := by
  decide +kernel

theorem interior412 : ∀ i : Fin 7,
    (⟨12 + i.val,by omega⟩ : Fin 19) ∉ boundary412 := by decide +kernel


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def relabel049_137 : Fin 19 ≃ Fin 19 where
  toFun := ConfigurationTable.lookup "ABCEFGHIJKLMNOPQRSD"
  invFun := ConfigurationTable.lookup "ABCSDEFGHIJKLMNOPQR"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion049_137 : (subdivide graph049 2 3 15) ≃g graph137 where
  toEquiv := (finSuccEquiv' (18 : Fin 19)).symm.trans relabel049_137
  map_rel_iff' := by decide +kernel

theorem triangle049_137 :
    (47 : Fin 80) ∈ ring049 ∧ table049.map.edge 47 = 46 ∧
      IsCyclicChain (fun x y => y = table049.map.node x) [46, 45, 48] ∧
      [46, 45, 48].map vertex049 = [3, 15, 2] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks049_137 : ∀ x y : Option (Fin 18),
    lifted marked049 x y ↔ marked137 (insertion049_137 x) (insertion049_137 y) := by
  decide +kernel

def tail049_137 : List (Fin 18) := [4, 5, 6, 7, 8, 9, 10, 0, 1]

theorem lower049_137 : boundary049.reverse.rotate 4 =
    2 :: 3 :: tail049_137 := by decide +kernel

theorem upper049_137 :
    ((BoundaryTriangleRepair.ports (2 : Fin 18) 3 tail049_137).map
      insertion049_137).reverse.rotate 1 = boundary137.reverse := by
  decide +kernel

theorem descend049_137
    (repair : RepairsContract graph137 marked137 boundary137.reverse) :
    RepairsContract graph049 marked049 boundary049.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower049_137]
  apply descent graph049 marked049 2 3 15 tail049_137
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion049_137
    (lifted marked049) marked137 marks049_137
    _ _ 1 upper049_137 repair


def relabel050_137 : Fin 19 ≃ Fin 19 where
  toFun := ConfigurationTable.lookup "ABCDEFGIJKLMNOPQRSH"
  invFun := ConfigurationTable.lookup "ABCDEFGSHIJKLMNOPQR"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion050_137 : (subdivide graph050 7 6 14) ≃g graph137 where
  toEquiv := (finSuccEquiv' (18 : Fin 19)).symm.trans relabel050_137
  map_rel_iff' := by decide +kernel

theorem triangle050_137 :
    (22 : Fin 80) ∈ ring050 ∧ table050.map.edge 22 = 23 ∧
      IsCyclicChain (fun x y => y = table050.map.node x) [23, 31, 24] ∧
      [23, 31, 24].map vertex050 = [6, 14, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks050_137 : ∀ x y : Option (Fin 18),
    lifted marked050 x y ↔ marked137 (insertion050_137 x) (insertion050_137 y) := by
  decide +kernel

def tail050_137 : List (Fin 18) := [5, 4, 3, 2, 1, 0, 10, 9, 8]

theorem lower050_137 : boundary050.reverse.rotate 4 =
    7 :: 6 :: tail050_137 := by decide +kernel

theorem upper050_137 :
    ((BoundaryTriangleRepair.ports (7 : Fin 18) 6 tail050_137).map
      insertion050_137).rotate 8 = boundary137.reverse := by
  decide +kernel

theorem descend050_137
    (repair : RepairsContract graph137 marked137 boundary137.reverse) :
    RepairsContract graph050 marked050 boundary050.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower050_137]
  apply descent graph050 marked050 7 6 14 tail050_137
    (by decide +kernel) (by decide +kernel)
  exact transport insertion050_137
    (lifted marked050) marked137 marks050_137
    _ _ 8 upper050_137 repair


def relabel125_412 : Fin 19 ≃ Fin 19 where
  toFun := ConfigurationTable.lookup "ABCDEFGHIJKMNOPQRSL"
  invFun := ConfigurationTable.lookup "ABCDEFGHIJKSLMNOPQR"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion125_412 : (subdivide graph125 0 10 11) ≃g graph412 where
  toEquiv := (finSuccEquiv' (18 : Fin 19)).symm.trans relabel125_412
  map_rel_iff' := by decide +kernel

theorem triangle125_412 :
    (12 : Fin 80) ∈ ring125 ∧ table125.map.edge 12 = 13 ∧
      IsCyclicChain (fun x y => y = table125.map.node x) [13, 21, 14] ∧
      [13, 21, 14].map vertex125 = [10, 11, 0] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks125_412 : ∀ x y : Option (Fin 18),
    lifted marked125 x y ↔ marked412 (insertion125_412 x) (insertion125_412 y) := by
  decide +kernel

def tail125_412 : List (Fin 18) := [9, 8, 7, 6, 5, 4, 3, 2, 1]

theorem lower125_412 : boundary125.reverse.rotate 10 =
    0 :: 10 :: tail125_412 := by decide +kernel

theorem upper125_412 :
    ((BoundaryTriangleRepair.ports (0 : Fin 18) 10 tail125_412).map
      insertion125_412).reverse.rotate 9 = boundary412.reverse := by
  decide +kernel

theorem descend125_412
    (repair : RepairsContract graph412 marked412 boundary412.reverse) :
    RepairsContract graph125 marked125 boundary125.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower125_412]
  apply descent graph125 marked125 0 10 11 tail125_412
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion125_412
    (lifted marked125) marked412 marks125_412
    _ _ 9 upper125_412 repair


def relabel338_359 : Fin 19 ≃ Fin 19 where
  toFun := ConfigurationTable.lookup "ABCDEFGIJKLMNOPQRSH"
  invFun := ConfigurationTable.lookup "ABCDEFGSHIJKLMNOPQR"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion338_359 : (subdivide graph338 7 6 13) ≃g graph359 where
  toEquiv := (finSuccEquiv' (18 : Fin 19)).symm.trans relabel338_359
  map_rel_iff' := by decide +kernel

theorem triangle338_359 :
    (32 : Fin 80) ∈ ring338 ∧ table338.map.edge 32 = 33 ∧
      IsCyclicChain (fun x y => y = table338.map.node x) [33, 43, 34] ∧
      [33, 43, 34].map vertex338 = [6, 13, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks338_359 : ∀ x y : Option (Fin 18),
    lifted marked338 x y ↔ marked359 (insertion338_359 x) (insertion338_359 y) := by
  decide +kernel

def tail338_359 : List (Fin 18) := [5, 4, 3, 2, 1, 0, 10, 9, 8]

theorem lower338_359 : boundary338.reverse.rotate 4 =
    7 :: 6 :: tail338_359 := by decide +kernel

theorem upper338_359 :
    ((BoundaryTriangleRepair.ports (7 : Fin 18) 6 tail338_359).map
      insertion338_359).rotate 8 = boundary359.reverse := by
  decide +kernel

theorem descend338_359
    (repair : RepairsContract graph359 marked359 boundary359.reverse) :
    RepairsContract graph338 marked338 boundary338.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower338_359]
  apply descent graph338 marked338 7 6 13 tail338_359
    (by decide +kernel) (by decide +kernel)
  exact transport insertion338_359
    (lifted marked338) marked359 marks338_359
    _ _ 8 upper338_359 repair


def relabel403_412 : Fin 19 ≃ Fin 19 where
  toFun := ConfigurationTable.lookup "ABCDEFGIJKLMNOPQRSH"
  invFun := ConfigurationTable.lookup "ABCDEFGSHIJKLMNOPQR"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion403_412 : (subdivide graph403 6 7 13) ≃g graph412 where
  toEquiv := (finSuccEquiv' (18 : Fin 19)).symm.trans relabel403_412
  map_rel_iff' := by decide +kernel

theorem triangle403_412 :
    (51 : Fin 80) ∈ ring403 ∧ table403.map.edge 51 = 50 ∧
      IsCyclicChain (fun x y => y = table403.map.node x) [50, 49, 56] ∧
      [50, 49, 56].map vertex403 = [7, 13, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks403_412 : ∀ x y : Option (Fin 18),
    lifted marked403 x y ↔ marked412 (insertion403_412 x) (insertion403_412 y) := by
  decide +kernel

def tail403_412 : List (Fin 18) := [8, 9, 10, 0, 1, 2, 3, 4, 5]

theorem lower403_412 : boundary403.reverse.rotate 8 =
    6 :: 7 :: tail403_412 := by decide +kernel

theorem upper403_412 :
    ((BoundaryTriangleRepair.ports (6 : Fin 18) 7 tail403_412).map
      insertion403_412).rotate 4 = boundary412.reverse := by
  decide +kernel

theorem descend403_412
    (repair : RepairsContract graph412 marked412 boundary412.reverse) :
    RepairsContract graph403 marked403 boundary403.reverse := by
  apply rotate_back _ _ _ 8
  rw [lower403_412]
  apply descent graph403 marked403 6 7 13 tail403_412
    (by decide +kernel) (by decide +kernel)
  exact transport insertion403_412
    (lifted marked403) marked412 marks403_412
    _ _ 4 upper403_412 repair


theorem base137 : CfReducible selected137 := by
  change CfReducible cf137
  exact Bulk.Cfg136.reducible 136 (by decide) (by decide)

theorem repair137 : RepairsContract graph137 marked137 boundary137.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base137.coclosure et ((source137 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace137 es).mp hs,ho⟩


theorem base359 : CfReducible selected359 := by
  change CfReducible cf359
  exact Bulk.Hyb358.reducible 358 (by decide) (by decide)

theorem repair359 : RepairsContract graph359 marked359 boundary359.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base359.coclosure et ((source359 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace359 es).mp hs,ho⟩


theorem base412 : CfReducible selected412 := by
  change CfReducible cf412
  exact Bulk.Hyb411.reducible 411 (by decide) (by decide)

theorem repair412 : RepairsContract graph412 marked412 boundary412.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base412.coclosure et ((source412 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace412 es).mp hs,ho⟩


theorem repair049 : RepairsContract graph049 marked049 boundary049.reverse :=
  descend049_137 repair137

theorem reducible049 : CfReducible selected049 := by
  refine ⟨valid049,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair049 et ((source049 et).mp ht) outside closed start
  exact ⟨es,(ringTrace049 es).mpr hs,ho⟩


theorem repair050 : RepairsContract graph050 marked050 boundary050.reverse :=
  descend050_137 repair137

theorem reducible050 : CfReducible selected050 := by
  refine ⟨valid050,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair050 et ((source050 et).mp ht) outside closed start
  exact ⟨es,(ringTrace050 es).mpr hs,ho⟩


theorem repair125 : RepairsContract graph125 marked125 boundary125.reverse :=
  descend125_412 repair412

theorem reducible125 : CfReducible selected125 := by
  refine ⟨valid125,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair125 et ((source125 et).mp ht) outside closed start
  exact ⟨es,(ringTrace125 es).mpr hs,ho⟩


theorem repair338 : RepairsContract graph338 marked338 boundary338.reverse :=
  descend338_359 repair359

theorem reducible338 : CfReducible selected338 := by
  refine ⟨valid338,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair338 et ((source338 et).mp ht) outside closed start
  exact ⟨es,(ringTrace338 es).mpr hs,ho⟩


theorem repair403 : RepairsContract graph403 marked403 boundary403.reverse :=
  descend403_412 repair412

theorem reducible403 : CfReducible selected403 := by
  refine ⟨valid403,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair403 et ((source403 et).mp ht) outside closed start
  exact ⟨es,(ringTrace403 es).mpr hs,ho⟩


end FourColor.R049DegreeRepair
