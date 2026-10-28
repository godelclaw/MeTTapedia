import MettapediaFourColor.R211DegreeInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Grp14_08
import FourColor.Bulk.Cfg.Grp14_09
import FourColor.Bulk.Cfg.Grp14_18

/-!
# Prescribed-degree sharing on the R211 embedded core

4 native members inherit 3 retained generator repairs through
boundary-triangle operations. The exact graphs, selected edges and ordered
boundary use one complete field and one shared exterior at each operation.
All lower independent original repair certificates are excluded by the audit.
-/

namespace FourColor.R211DegreeRepair

open Color R211DegreeInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked211 (x y : Fin 22) : Prop :=
  (x=4 ∧ y=17) ∨ (x=17 ∧ y=4) ∨
  (x=13 ∧ y=16) ∨ (x=16 ∧ y=13) ∨
  (x=17 ∧ y=18) ∨ (x=18 ∧ y=17)
instance (x y) : Decidable (marked211 x y) := by unfold marked211; infer_instance

theorem marks211 : ∀ d : Fin 100,
    marked211 (vertex211 d) (vertex211 (table211.map.edge d)) ↔
      d ∈ table211.map.insertE darts211 := by decide +kernel

theorem source211 (et : List Color) :
    (cfmap selected211).map.CcRingTrace (cfcontract selected211)
      (cfring selected211).reverse et ↔
      ContractTrace graph211 marked211 boundary211.reverse et := by
  rw [contractTrace211]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces211 marked211 darts211
      marks211).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces211 marked211 darts211
      marks211 k,hk⟩

/-- Count the actual neighbours of each of the 9 interior vertices. -/
theorem prescribed211 :
    (List.finRange 9).map (fun i =>
      (Finset.univ.filter (fun v : Fin 22 =>
        graph211.Adj ⟨13 + i.val,by omega⟩ v)).card) = [7, 6, 6, 5, 7, 5, 5, 6, 5] := by
  decide +kernel

theorem interior211 : ∀ i : Fin 9,
    (⟨13 + i.val,by omega⟩ : Fin 22) ∉ boundary211 := by decide +kernel


def marked272 (x y : Fin 22) : Prop :=
  (x=4 ∧ y=17) ∨ (x=17 ∧ y=4) ∨
  (x=13 ∧ y=16) ∨ (x=16 ∧ y=13) ∨
  (x=17 ∧ y=18) ∨ (x=18 ∧ y=17)
instance (x y) : Decidable (marked272 x y) := by unfold marked272; infer_instance

theorem marks272 : ∀ d : Fin 100,
    marked272 (vertex272 d) (vertex272 (table272.map.edge d)) ↔
      d ∈ table272.map.insertE darts272 := by decide +kernel

theorem source272 (et : List Color) :
    (cfmap selected272).map.CcRingTrace (cfcontract selected272)
      (cfring selected272).reverse et ↔
      ContractTrace graph272 marked272 boundary272.reverse et := by
  rw [contractTrace272]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces272 marked272 darts272
      marks272).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces272 marked272 darts272
      marks272 k,hk⟩

/-- Count the actual neighbours of each of the 9 interior vertices. -/
theorem prescribed272 :
    (List.finRange 9).map (fun i =>
      (Finset.univ.filter (fun v : Fin 22 =>
        graph272.Adj ⟨13 + i.val,by omega⟩ v)).card) = [7, 5, 7, 5, 7, 5, 5, 6, 5] := by
  decide +kernel

theorem interior272 : ∀ i : Fin 9,
    (⟨13 + i.val,by omega⟩ : Fin 22) ∉ boundary272 := by decide +kernel


def marked273 (x y : Fin 22) : Prop :=
  (x=13 ∧ y=15) ∨ (x=15 ∧ y=13)
instance (x y) : Decidable (marked273 x y) := by unfold marked273; infer_instance

theorem marks273 : ∀ d : Fin 100,
    marked273 (vertex273 d) (vertex273 (table273.map.edge d)) ↔
      d ∈ table273.map.insertE darts273 := by decide +kernel

theorem source273 (et : List Color) :
    (cfmap selected273).map.CcRingTrace (cfcontract selected273)
      (cfring selected273).reverse et ↔
      ContractTrace graph273 marked273 boundary273.reverse et := by
  rw [contractTrace273]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces273 marked273 darts273
      marks273).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces273 marked273 darts273
      marks273 k,hk⟩

/-- Count the actual neighbours of each of the 9 interior vertices. -/
theorem prescribed273 :
    (List.finRange 9).map (fun i =>
      (Finset.univ.filter (fun v : Fin 22 =>
        graph273.Adj ⟨13 + i.val,by omega⟩ v)).card) = [7, 5, 7, 5, 6, 7, 5, 5, 5] := by
  decide +kernel

theorem interior273 : ∀ i : Fin 9,
    (⟨13 + i.val,by omega⟩ : Fin 22) ∉ boundary273 := by decide +kernel


def marked295 (x y : Fin 23) : Prop :=
  (x=14 ∧ y=16) ∨ (x=16 ∧ y=14)
instance (x y) : Decidable (marked295 x y) := by unfold marked295; infer_instance

theorem marks295 : ∀ d : Fin 104,
    marked295 (vertex295 d) (vertex295 (table295.map.edge d)) ↔
      d ∈ table295.map.insertE darts295 := by decide +kernel

theorem source295 (et : List Color) :
    (cfmap selected295).map.CcRingTrace (cfcontract selected295)
      (cfring selected295).reverse et ↔
      ContractTrace graph295 marked295 boundary295.reverse et := by
  rw [contractTrace295]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces295 marked295 darts295
      marks295).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces295 marked295 darts295
      marks295 k,hk⟩

/-- Count the actual neighbours of each of the 9 interior vertices. -/
theorem prescribed295 :
    (List.finRange 9).map (fun i =>
      (Finset.univ.filter (fun v : Fin 23 =>
        graph295.Adj ⟨14 + i.val,by omega⟩ v)).card) = [7, 5, 7, 6, 6, 7, 5, 5, 5] := by
  decide +kernel

theorem interior295 : ∀ i : Fin 9,
    (⟨14 + i.val,by omega⟩ : Fin 23) ∉ boundary295 := by decide +kernel


def marked299 (x y : Fin 23) : Prop :=
  (x=4 ∧ y=18) ∨ (x=18 ∧ y=4) ∨
  (x=14 ∧ y=17) ∨ (x=17 ∧ y=14) ∨
  (x=18 ∧ y=19) ∨ (x=19 ∧ y=18)
instance (x y) : Decidable (marked299 x y) := by unfold marked299; infer_instance

theorem marks299 : ∀ d : Fin 104,
    marked299 (vertex299 d) (vertex299 (table299.map.edge d)) ↔
      d ∈ table299.map.insertE darts299 := by decide +kernel

theorem source299 (et : List Color) :
    (cfmap selected299).map.CcRingTrace (cfcontract selected299)
      (cfring selected299).reverse et ↔
      ContractTrace graph299 marked299 boundary299.reverse et := by
  rw [contractTrace299]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces299 marked299 darts299
      marks299).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces299 marked299 darts299
      marks299 k,hk⟩

/-- Count the actual neighbours of each of the 9 interior vertices. -/
theorem prescribed299 :
    (List.finRange 9).map (fun i =>
      (Finset.univ.filter (fun v : Fin 23 =>
        graph299.Adj ⟨14 + i.val,by omega⟩ v)).card) = [7, 6, 7, 5, 7, 5, 5, 6, 5] := by
  decide +kernel

theorem interior299 : ∀ i : Fin 9,
    (⟨14 + i.val,by omega⟩ : Fin 23) ∉ boundary299 := by decide +kernel


def marked480 (x y : Fin 22) : Prop :=
  (x=6 ∧ y=17) ∨ (x=17 ∧ y=6) ∨
  (x=13 ∧ y=17) ∨ (x=17 ∧ y=13) ∨
  (x=17 ∧ y=20) ∨ (x=20 ∧ y=17)
instance (x y) : Decidable (marked480 x y) := by unfold marked480; infer_instance

theorem marks480 : ∀ d : Fin 100,
    marked480 (vertex480 d) (vertex480 (table480.map.edge d)) ↔
      d ∈ table480.map.insertE darts480 := by decide +kernel

theorem source480 (et : List Color) :
    (cfmap selected480).map.CcRingTrace (cfcontract selected480)
      (cfring selected480).reverse et ↔
      ContractTrace graph480 marked480 boundary480.reverse et := by
  rw [contractTrace480]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces480 marked480 darts480
      marks480).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces480 marked480 darts480
      marks480 k,hk⟩

/-- Count the actual neighbours of each of the 9 interior vertices. -/
theorem prescribed480 :
    (List.finRange 9).map (fun i =>
      (Finset.univ.filter (fun v : Fin 22 =>
        graph480.Adj ⟨13 + i.val,by omega⟩ v)).card) = [8, 5, 5, 6, 6, 7, 5, 5, 5] := by
  decide +kernel

theorem interior480 : ∀ i : Fin 9,
    (⟨13 + i.val,by omega⟩ : Fin 22) ∉ boundary480 := by decide +kernel


def marked511 (x y : Fin 23) : Prop :=
  (x=6 ∧ y=18) ∨ (x=18 ∧ y=6) ∨
  (x=14 ∧ y=18) ∨ (x=18 ∧ y=14) ∨
  (x=18 ∧ y=21) ∨ (x=21 ∧ y=18)
instance (x y) : Decidable (marked511 x y) := by unfold marked511; infer_instance

theorem marks511 : ∀ d : Fin 104,
    marked511 (vertex511 d) (vertex511 (table511.map.edge d)) ↔
      d ∈ table511.map.insertE darts511 := by decide +kernel

theorem source511 (et : List Color) :
    (cfmap selected511).map.CcRingTrace (cfcontract selected511)
      (cfring selected511).reverse et ↔
      ContractTrace graph511 marked511 boundary511.reverse et := by
  rw [contractTrace511]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces511 marked511 darts511
      marks511).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces511 marked511 darts511
      marks511 k,hk⟩

/-- Count the actual neighbours of each of the 9 interior vertices. -/
theorem prescribed511 :
    (List.finRange 9).map (fun i =>
      (Finset.univ.filter (fun v : Fin 23 =>
        graph511.Adj ⟨14 + i.val,by omega⟩ v)).card) = [8, 6, 5, 6, 6, 7, 5, 5, 5] := by
  decide +kernel

theorem interior511 : ∀ i : Fin 9,
    (⟨14 + i.val,by omega⟩ : Fin 23) ∉ boundary511 := by decide +kernel


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def relabel211_299 : Fin 23 ≃ Fin 23 where
  toFun := ConfigurationTable.lookup "ABCDEFGHJKLMNOPQRSTUVWI"
  invFun := ConfigurationTable.lookup "ABCDEFGHWIJKLMNOPQRSTUV"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion211_299 : (subdivide graph211 8 7 15) ≃g graph299 where
  toEquiv := (finSuccEquiv' (22 : Fin 23)).symm.trans relabel211_299
  map_rel_iff' := by decide +kernel

theorem triangle211_299 :
    (22 : Fin 100) ∈ ring211 ∧ table211.map.edge 22 = 23 ∧
      IsCyclicChain (fun x y => y = table211.map.node x) [23, 33, 24] ∧
      [23, 33, 24].map vertex211 = [7, 15, 8] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks211_299 : ∀ x y : Option (Fin 22),
    lifted marked211 x y ↔ marked299 (insertion211_299 x) (insertion211_299 y) := by
  decide +kernel

def tail211_299 : List (Fin 22) := [6, 5, 4, 3, 2, 1, 0, 12, 11, 10, 9]

theorem lower211_299 : boundary211.reverse.rotate 4 =
    8 :: 7 :: tail211_299 := by decide +kernel

theorem upper211_299 :
    ((BoundaryTriangleRepair.ports (8 : Fin 22) 7 tail211_299).map
      insertion211_299).rotate 10 = boundary299.reverse := by
  decide +kernel

theorem descend211_299
    (repair : RepairsContract graph299 marked299 boundary299.reverse) :
    RepairsContract graph211 marked211 boundary211.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower211_299]
  apply descent graph211 marked211 8 7 15 tail211_299
    (by decide +kernel) (by decide +kernel)
  exact transport insertion211_299
    (lifted marked211) marked299 marks211_299
    _ _ 10 upper211_299 repair


def relabel272_299 : Fin 23 ≃ Fin 23 where
  toFun := ConfigurationTable.lookup "ABCDEFGHIJKLNOPQRSTUVWM"
  invFun := ConfigurationTable.lookup "ABCDEFGHIJKLWMNOPQRSTUV"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion272_299 : (subdivide graph272 12 11 14) ≃g graph299 where
  toEquiv := (finSuccEquiv' (22 : Fin 23)).symm.trans relabel272_299
  map_rel_iff' := by decide +kernel

theorem triangle272_299 :
    (57 : Fin 100) ∈ ring272 ∧ table272.map.edge 57 = 56 ∧
      IsCyclicChain (fun x y => y = table272.map.node x) [56, 55, 62] ∧
      [56, 55, 62].map vertex272 = [11, 14, 12] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks272_299 : ∀ x y : Option (Fin 22),
    lifted marked272 x y ↔ marked299 (insertion272_299 x) (insertion272_299 y) := by
  decide +kernel

def tail272_299 : List (Fin 22) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

theorem lower272_299 : boundary272.reverse.rotate 12 =
    12 :: 11 :: tail272_299 := by decide +kernel

theorem upper272_299 :
    ((BoundaryTriangleRepair.ports (12 : Fin 22) 11 tail272_299).map
      insertion272_299).rotate 0 = boundary299.reverse := by
  decide +kernel

theorem descend272_299
    (repair : RepairsContract graph299 marked299 boundary299.reverse) :
    RepairsContract graph272 marked272 boundary272.reverse := by
  apply rotate_back _ _ _ 12
  rw [lower272_299]
  apply descent graph272 marked272 12 11 14 tail272_299
    (by decide +kernel) (by decide +kernel)
  exact transport insertion272_299
    (lifted marked272) marked299 marks272_299
    _ _ 0 upper272_299 repair


def relabel273_295 : Fin 23 ≃ Fin 23 where
  toFun := ConfigurationTable.lookup "ABCDEFGIJKLMNOPQRSTUVWH"
  invFun := ConfigurationTable.lookup "ABCDEFGWHIJKLMNOPQRSTUV"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion273_295 : (subdivide graph273 6 7 16) ≃g graph295 where
  toEquiv := (finSuccEquiv' (22 : Fin 23)).symm.trans relabel273_295
  map_rel_iff' := by decide +kernel

theorem triangle273_295 :
    (49 : Fin 100) ∈ ring273 ∧ table273.map.edge 49 = 48 ∧
      IsCyclicChain (fun x y => y = table273.map.node x) [48, 47, 50] ∧
      [48, 47, 50].map vertex273 = [7, 16, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks273_295 : ∀ x y : Option (Fin 22),
    lifted marked273 x y ↔ marked295 (insertion273_295 x) (insertion273_295 y) := by
  decide +kernel

def tail273_295 : List (Fin 22) := [8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5]

theorem lower273_295 : boundary273.reverse.rotate 10 =
    6 :: 7 :: tail273_295 := by decide +kernel

theorem upper273_295 :
    ((BoundaryTriangleRepair.ports (6 : Fin 22) 7 tail273_295).map
      insertion273_295).rotate 4 = boundary295.reverse := by
  decide +kernel

theorem descend273_295
    (repair : RepairsContract graph295 marked295 boundary295.reverse) :
    RepairsContract graph273 marked273 boundary273.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower273_295]
  apply descent graph273 marked273 6 7 16 tail273_295
    (by decide +kernel) (by decide +kernel)
  exact transport insertion273_295
    (lifted marked273) marked295 marks273_295
    _ _ 4 upper273_295 repair


def relabel480_511 : Fin 23 ≃ Fin 23 where
  toFun := ConfigurationTable.lookup "ABCDEFGHIJKMNOPQRSTUVWL"
  invFun := ConfigurationTable.lookup "ABCDEFGHIJKWLMNOPQRSTUV"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion480_511 : (subdivide graph480 11 10 14) ≃g graph511 where
  toEquiv := (finSuccEquiv' (22 : Fin 23)).symm.trans relabel480_511
  map_rel_iff' := by decide +kernel

theorem triangle480_511 :
    (22 : Fin 100) ∈ ring480 ∧ table480.map.edge 22 = 23 ∧
      IsCyclicChain (fun x y => y = table480.map.node x) [23, 31, 24] ∧
      [23, 31, 24].map vertex480 = [10, 14, 11] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks480_511 : ∀ x y : Option (Fin 22),
    lifted marked480 x y ↔ marked511 (insertion480_511 x) (insertion480_511 y) := by
  decide +kernel

def tail480_511 : List (Fin 22) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12]

theorem lower480_511 : boundary480.reverse.rotate 2 =
    11 :: 10 :: tail480_511 := by decide +kernel

theorem upper480_511 :
    ((BoundaryTriangleRepair.ports (11 : Fin 22) 10 tail480_511).map
      insertion480_511).rotate 12 = boundary511.reverse := by
  decide +kernel

theorem descend480_511
    (repair : RepairsContract graph511 marked511 boundary511.reverse) :
    RepairsContract graph480 marked480 boundary480.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower480_511]
  apply descent graph480 marked480 11 10 14 tail480_511
    (by decide +kernel) (by decide +kernel)
  exact transport insertion480_511
    (lifted marked480) marked511 marks480_511
    _ _ 12 upper480_511 repair


theorem base295 : CfReducible selected295 := by
  change CfReducible cf295
  exact Bulk.Cfg294.reducible 294 (by decide) (by decide)

theorem repair295 : RepairsContract graph295 marked295 boundary295.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base295.coclosure et ((source295 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace295 es).mp hs,ho⟩


theorem base299 : CfReducible selected299 := by
  change CfReducible cf299
  exact Bulk.Cfg298.reducible 298 (by decide) (by decide)

theorem repair299 : RepairsContract graph299 marked299 boundary299.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base299.coclosure et ((source299 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace299 es).mp hs,ho⟩


theorem base511 : CfReducible selected511 := by
  change CfReducible cf511
  exact Bulk.Cfg510.reducible 510 (by decide) (by decide)

theorem repair511 : RepairsContract graph511 marked511 boundary511.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base511.coclosure et ((source511 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace511 es).mp hs,ho⟩


theorem repair211 : RepairsContract graph211 marked211 boundary211.reverse :=
  descend211_299 repair299

theorem reducible211 : CfReducible selected211 := by
  refine ⟨valid211,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair211 et ((source211 et).mp ht) outside closed start
  exact ⟨es,(ringTrace211 es).mpr hs,ho⟩


theorem repair272 : RepairsContract graph272 marked272 boundary272.reverse :=
  descend272_299 repair299

theorem reducible272 : CfReducible selected272 := by
  refine ⟨valid272,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair272 et ((source272 et).mp ht) outside closed start
  exact ⟨es,(ringTrace272 es).mpr hs,ho⟩


theorem repair273 : RepairsContract graph273 marked273 boundary273.reverse :=
  descend273_295 repair295

theorem reducible273 : CfReducible selected273 := by
  refine ⟨valid273,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair273 et ((source273 et).mp ht) outside closed start
  exact ⟨es,(ringTrace273 es).mpr hs,ho⟩


theorem repair480 : RepairsContract graph480 marked480 boundary480.reverse :=
  descend480_511 repair511

theorem reducible480 : CfReducible selected480 := by
  refine ⟨valid480,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair480 et ((source480 et).mp ht) outside closed start
  exact ⟨es,(ringTrace480 es).mpr hs,ho⟩


end FourColor.R211DegreeRepair
