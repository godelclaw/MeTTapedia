import MettapediaFourColor.R104DegreeInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Grp13_07
import FourColor.Bulk.Cfg.Grp13_11

/-!
# Prescribed-degree sharing on the R104 embedded core

4 native members inherit 2 retained generator repairs through
boundary-triangle operations. The exact graphs, selected edges and ordered
boundary use one complete field and one shared exterior at each operation.
All lower independent original repair certificates are excluded by the audit.
-/

namespace FourColor.R104DegreeRepair

open Color R104DegreeInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked155 (x y : Fin 20) : Prop :=
  (x=4 ∧ y=15) ∨ (x=15 ∧ y=4) ∨
  (x=6 ∧ y=15) ∨ (x=15 ∧ y=6) ∨
  (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked155 x y) := by unfold marked155; infer_instance

theorem marks155 : ∀ d : Fin 90,
    marked155 (vertex155 d) (vertex155 (table155.map.edge d)) ↔
      d ∈ table155.map.insertE darts155 := by decide +kernel

theorem source155 (et : List Color) :
    (cfmap selected155).map.CcRingTrace (cfcontract selected155)
      (cfring selected155).reverse et ↔
      ContractTrace graph155 marked155 boundary155.reverse et := by
  rw [contractTrace155]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces155 marked155 darts155
      marks155).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces155 marked155 darts155
      marks155 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed155 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 20 =>
        graph155.Adj ⟨12 + i.val,by omega⟩ v)).card) = [7, 5, 7, 6, 5, 6, 5, 5] := by
  decide +kernel

theorem interior155 : ∀ i : Fin 8,
    (⟨12 + i.val,by omega⟩ : Fin 20) ∉ boundary155 := by decide +kernel


def marked156 (x y : Fin 20) : Prop :=
  (x=8 ∧ y=14) ∨ (x=14 ∧ y=8) ∨
  (x=12 ∧ y=15) ∨ (x=15 ∧ y=12) ∨
  (x=13 ∧ y=14) ∨ (x=14 ∧ y=13)
instance (x y) : Decidable (marked156 x y) := by unfold marked156; infer_instance

theorem marks156 : ∀ d : Fin 90,
    marked156 (vertex156 d) (vertex156 (table156.map.edge d)) ↔
      d ∈ table156.map.insertE darts156 := by decide +kernel

theorem source156 (et : List Color) :
    (cfmap selected156).map.CcRingTrace (cfcontract selected156)
      (cfring selected156).reverse et ↔
      ContractTrace graph156 marked156 boundary156.reverse et := by
  rw [contractTrace156]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces156 marked156 darts156
      marks156).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces156 marked156 darts156
      marks156 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed156 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 20 =>
        graph156.Adj ⟨12 + i.val,by omega⟩ v)).card) = [7, 5, 7, 5, 6, 6, 5, 5] := by
  decide +kernel

theorem interior156 : ∀ i : Fin 8,
    (⟨12 + i.val,by omega⟩ : Fin 20) ∉ boundary156 := by decide +kernel


def marked248 (x y : Fin 20) : Prop :=
  (x=3 ∧ y=16) ∨ (x=16 ∧ y=3) ∨
  (x=12 ∧ y=15) ∨ (x=15 ∧ y=12) ∨
  (x=16 ∧ y=17) ∨ (x=17 ∧ y=16)
instance (x y) : Decidable (marked248 x y) := by unfold marked248; infer_instance

theorem marks248 : ∀ d : Fin 90,
    marked248 (vertex248 d) (vertex248 (table248.map.edge d)) ↔
      d ∈ table248.map.insertE darts248 := by decide +kernel

theorem source248 (et : List Color) :
    (cfmap selected248).map.CcRingTrace (cfcontract selected248)
      (cfring selected248).reverse et ↔
      ContractTrace graph248 marked248 boundary248.reverse et := by
  rw [contractTrace248]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces248 marked248 darts248
      marks248).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces248 marked248 darts248
      marks248 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed248 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 20 =>
        graph248.Adj ⟨12 + i.val,by omega⟩ v)).card) = [7, 5, 7, 5, 7, 5, 5, 5] := by
  decide +kernel

theorem interior248 : ∀ i : Fin 8,
    (⟨12 + i.val,by omega⟩ : Fin 20) ∉ boundary248 := by decide +kernel


def marked265 (x y : Fin 21) : Prop :=
  (x=9 ∧ y=15) ∨ (x=15 ∧ y=9) ∨
  (x=13 ∧ y=16) ∨ (x=16 ∧ y=13) ∨
  (x=14 ∧ y=15) ∨ (x=15 ∧ y=14)
instance (x y) : Decidable (marked265 x y) := by unfold marked265; infer_instance

theorem marks265 : ∀ d : Fin 94,
    marked265 (vertex265 d) (vertex265 (table265.map.edge d)) ↔
      d ∈ table265.map.insertE darts265 := by decide +kernel

theorem source265 (et : List Color) :
    (cfmap selected265).map.CcRingTrace (cfcontract selected265)
      (cfring selected265).reverse et ↔
      ContractTrace graph265 marked265 boundary265.reverse et := by
  rw [contractTrace265]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces265 marked265 darts265
      marks265).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces265 marked265 darts265
      marks265 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed265 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 21 =>
        graph265.Adj ⟨13 + i.val,by omega⟩ v)).card) = [7, 5, 7, 5, 7, 6, 5, 5] := by
  decide +kernel

theorem interior265 : ∀ i : Fin 8,
    (⟨13 + i.val,by omega⟩ : Fin 21) ∉ boundary265 := by decide +kernel


def marked435 (x y : Fin 20) : Prop :=
  (x=5 ∧ y=15) ∨ (x=15 ∧ y=5) ∨
  (x=7 ∧ y=15) ∨ (x=15 ∧ y=7) ∨
  (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked435 x y) := by unfold marked435; infer_instance

theorem marks435 : ∀ d : Fin 90,
    marked435 (vertex435 d) (vertex435 (table435.map.edge d)) ↔
      d ∈ table435.map.insertE darts435 := by decide +kernel

theorem source435 (et : List Color) :
    (cfmap selected435).map.CcRingTrace (cfcontract selected435)
      (cfring selected435).reverse et ↔
      ContractTrace graph435 marked435 boundary435.reverse et := by
  rw [contractTrace435]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces435 marked435 darts435
      marks435).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces435 marked435 darts435
      marks435 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed435 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 20 =>
        graph435.Adj ⟨12 + i.val,by omega⟩ v)).card) = [8, 5, 5, 6, 7, 5, 5, 5] := by
  decide +kernel

theorem interior435 : ∀ i : Fin 8,
    (⟨12 + i.val,by omega⟩ : Fin 20) ∉ boundary435 := by decide +kernel


def marked471 (x y : Fin 21) : Prop :=
  (x=4 ∧ y=16) ∨ (x=16 ∧ y=4) ∨
  (x=6 ∧ y=16) ∨ (x=16 ∧ y=6) ∨
  (x=13 ∧ y=16) ∨ (x=16 ∧ y=13)
instance (x y) : Decidable (marked471 x y) := by unfold marked471; infer_instance

theorem marks471 : ∀ d : Fin 94,
    marked471 (vertex471 d) (vertex471 (table471.map.edge d)) ↔
      d ∈ table471.map.insertE darts471 := by decide +kernel

theorem source471 (et : List Color) :
    (cfmap selected471).map.CcRingTrace (cfcontract selected471)
      (cfring selected471).reverse et ↔
      ContractTrace graph471 marked471 boundary471.reverse et := by
  rw [contractTrace471]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces471 marked471 darts471
      marks471).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces471 marked471 darts471
      marks471 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed471 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 21 =>
        graph471.Adj ⟨13 + i.val,by omega⟩ v)).card) = [8, 5, 7, 6, 5, 6, 5, 5] := by
  decide +kernel

theorem interior471 : ∀ i : Fin 8,
    (⟨13 + i.val,by omega⟩ : Fin 21) ∉ boundary471 := by decide +kernel


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def relabel155_471 : Fin 21 ≃ Fin 21 where
  toFun := ConfigurationTable.lookup "ABCDEFGHIJKLNOPQRSTUM"
  invFun := ConfigurationTable.lookup "ABCDEFGHIJKLUMNOPQRST"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion155_471 : (subdivide graph155 0 11 12) ≃g graph471 where
  toEquiv := (finSuccEquiv' (20 : Fin 21)).symm.trans relabel155_471
  map_rel_iff' := by decide +kernel

theorem triangle155_471 :
    (12 : Fin 90) ∈ ring155 ∧ table155.map.edge 12 = 13 ∧
      IsCyclicChain (fun x y => y = table155.map.node x) [13, 23, 14] ∧
      [13, 23, 14].map vertex155 = [11, 12, 0] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks155_471 : ∀ x y : Option (Fin 20),
    lifted marked155 x y ↔ marked471 (insertion155_471 x) (insertion155_471 y) := by
  decide +kernel

def tail155_471 : List (Fin 20) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1]

theorem lower155_471 : boundary155.reverse.rotate 10 =
    0 :: 11 :: tail155_471 := by decide +kernel

theorem upper155_471 :
    ((BoundaryTriangleRepair.ports (0 : Fin 20) 11 tail155_471).map
      insertion155_471).reverse.rotate 10 = boundary471.reverse := by
  decide +kernel

theorem descend155_471
    (repair : RepairsContract graph471 marked471 boundary471.reverse) :
    RepairsContract graph155 marked155 boundary155.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower155_471]
  apply descent graph155 marked155 0 11 12 tail155_471
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion155_471
    (lifted marked155) marked471 marks155_471
    _ _ 10 upper155_471 repair


def relabel156_265 : Fin 21 ≃ Fin 21 where
  toFun := ConfigurationTable.lookup "ABCDEGHIJKLMNOPQRSTUF"
  invFun := ConfigurationTable.lookup "ABCDEUFGHIJKLMNOPQRST"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion156_265 : (subdivide graph156 5 4 16) ≃g graph265 where
  toEquiv := (finSuccEquiv' (20 : Fin 21)).symm.trans relabel156_265
  map_rel_iff' := by decide +kernel

theorem triangle156_265 :
    (50 : Fin 90) ∈ ring156 ∧ table156.map.edge 50 = 51 ∧
      IsCyclicChain (fun x y => y = table156.map.node x) [51, 59, 52] ∧
      [51, 59, 52].map vertex156 = [4, 16, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks156_265 : ∀ x y : Option (Fin 20),
    lifted marked156 x y ↔ marked265 (insertion156_265 x) (insertion156_265 y) := by
  decide +kernel

def tail156_265 : List (Fin 20) := [3, 2, 1, 0, 11, 10, 9, 8, 7, 6]

theorem lower156_265 : boundary156.reverse.rotate 5 =
    5 :: 4 :: tail156_265 := by decide +kernel

theorem upper156_265 :
    ((BoundaryTriangleRepair.ports (5 : Fin 20) 4 tail156_265).map
      insertion156_265).rotate 8 = boundary265.reverse := by
  decide +kernel

theorem descend156_265
    (repair : RepairsContract graph265 marked265 boundary265.reverse) :
    RepairsContract graph156 marked156 boundary156.reverse := by
  apply rotate_back _ _ _ 5
  rw [lower156_265]
  apply descent graph156 marked156 5 4 16 tail156_265
    (by decide +kernel) (by decide +kernel)
  exact transport insertion156_265
    (lifted marked156) marked265 marks156_265
    _ _ 8 upper156_265 repair


def relabel248_265 : Fin 21 ≃ Fin 21 where
  toFun := ConfigurationTable.lookup "MLKJIHGFEDCANSRQPOUTB"
  invFun := ConfigurationTable.lookup "LUKJIHGFEDCBAMRQPONTS"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion248_265 : (subdivide graph248 10 11 13) ≃g graph265 where
  toEquiv := (finSuccEquiv' (20 : Fin 21)).symm.trans relabel248_265
  map_rel_iff' := by decide +kernel

theorem triangle248_265 :
    (59 : Fin 90) ∈ ring248 ∧ table248.map.edge 59 = 58 ∧
      IsCyclicChain (fun x y => y = table248.map.node x) [58, 57, 60] ∧
      [58, 57, 60].map vertex248 = [11, 13, 10] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks248_265 : ∀ x y : Option (Fin 20),
    lifted marked248 x y ↔ marked265 (insertion248_265 x) (insertion248_265 y) := by
  decide +kernel

def tail248_265 : List (Fin 20) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

theorem lower248_265 : boundary248.reverse.rotate 9 =
    10 :: 11 :: tail248_265 := by decide +kernel

theorem upper248_265 :
    ((BoundaryTriangleRepair.ports (10 : Fin 20) 11 tail248_265).map
      insertion248_265).rotate 4 = boundary265.reverse := by
  decide +kernel

theorem descend248_265
    (repair : RepairsContract graph265 marked265 boundary265.reverse) :
    RepairsContract graph248 marked248 boundary248.reverse := by
  apply rotate_back _ _ _ 9
  rw [lower248_265]
  apply descent graph248 marked248 10 11 13 tail248_265
    (by decide +kernel) (by decide +kernel)
  exact transport insertion248_265
    (lifted marked248) marked265 marks248_265
    _ _ 4 upper248_265 repair


def relabel435_471 : Fin 21 ≃ Fin 21 where
  toFun := ConfigurationTable.lookup "LKJIHGFEDCAMNSRQPOUTB"
  invFun := ConfigurationTable.lookup "KUJIHGFEDCBALMRQPONTS"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion435_471 : (subdivide graph435 10 9 13) ≃g graph471 where
  toEquiv := (finSuccEquiv' (20 : Fin 21)).symm.trans relabel435_471
  map_rel_iff' := by decide +kernel

theorem triangle435_471 :
    (12 : Fin 90) ∈ ring435 ∧ table435.map.edge 12 = 13 ∧
      IsCyclicChain (fun x y => y = table435.map.node x) [13, 21, 14] ∧
      [13, 21, 14].map vertex435 = [9, 13, 10] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks435_471 : ∀ x y : Option (Fin 20),
    lifted marked435 x y ↔ marked471 (insertion435_471 x) (insertion435_471 y) := by
  decide +kernel

def tail435_471 : List (Fin 20) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 11]

theorem lower435_471 : boundary435.reverse.rotate 2 =
    10 :: 9 :: tail435_471 := by decide +kernel

theorem upper435_471 :
    ((BoundaryTriangleRepair.ports (10 : Fin 20) 9 tail435_471).map
      insertion435_471).rotate 11 = boundary471.reverse := by
  decide +kernel

theorem descend435_471
    (repair : RepairsContract graph471 marked471 boundary471.reverse) :
    RepairsContract graph435 marked435 boundary435.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower435_471]
  apply descent graph435 marked435 10 9 13 tail435_471
    (by decide +kernel) (by decide +kernel)
  exact transport insertion435_471
    (lifted marked435) marked471 marks435_471
    _ _ 11 upper435_471 repair


theorem base265 : CfReducible selected265 := by
  change CfReducible cf265
  exact Bulk.Cfg264.reducible 264 (by decide) (by decide)

theorem repair265 : RepairsContract graph265 marked265 boundary265.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base265.coclosure et ((source265 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace265 es).mp hs,ho⟩


theorem base471 : CfReducible selected471 := by
  change CfReducible cf471
  exact Bulk.Cfg470.reducible 470 (by decide) (by decide)

theorem repair471 : RepairsContract graph471 marked471 boundary471.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base471.coclosure et ((source471 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace471 es).mp hs,ho⟩


theorem repair155 : RepairsContract graph155 marked155 boundary155.reverse :=
  descend155_471 repair471

theorem reducible155 : CfReducible selected155 := by
  refine ⟨valid155,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair155 et ((source155 et).mp ht) outside closed start
  exact ⟨es,(ringTrace155 es).mpr hs,ho⟩


theorem repair156 : RepairsContract graph156 marked156 boundary156.reverse :=
  descend156_265 repair265

theorem reducible156 : CfReducible selected156 := by
  refine ⟨valid156,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair156 et ((source156 et).mp ht) outside closed start
  exact ⟨es,(ringTrace156 es).mpr hs,ho⟩


theorem repair248 : RepairsContract graph248 marked248 boundary248.reverse :=
  descend248_265 repair265

theorem reducible248 : CfReducible selected248 := by
  refine ⟨valid248,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair248 et ((source248 et).mp ht) outside closed start
  exact ⟨es,(ringTrace248 es).mpr hs,ho⟩


theorem repair435 : RepairsContract graph435 marked435 boundary435.reverse :=
  descend435_471 repair471

theorem reducible435 : CfReducible selected435 := by
  refine ⟨valid435,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair435 et ((source435 et).mp ht) outside closed start
  exact ⟨es,(ringTrace435 es).mpr hs,ho⟩


end FourColor.R104DegreeRepair
