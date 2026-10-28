import MettapediaFourColor.R184DegreeInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Hyb252
import FourColor.Bulk.Cfg.Hyb448

/-!
# Prescribed-degree sharing on the R184 embedded core

2 native members inherit 2 retained generator repairs through
boundary-triangle operations. The exact graphs, selected edges and ordered
boundary use one complete field and one shared exterior at each operation.
All lower independent original repair certificates are excluded by the audit.
-/

namespace FourColor.R184DegreeRepair

open Color R184DegreeInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked243 (x y : Fin 20) : Prop :=
  (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked243 x y) := by unfold marked243; infer_instance

theorem marks243 : ∀ d : Fin 90,
    marked243 (vertex243 d) (vertex243 (table243.map.edge d)) ↔
      d ∈ table243.map.insertE darts243 := by decide +kernel

theorem source243 (et : List Color) :
    (cfmap selected243).map.CcRingTrace (cfcontract selected243)
      (cfring selected243).reverse et ↔
      ContractTrace graph243 marked243 boundary243.reverse et := by
  rw [contractTrace243]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces243 marked243 darts243
      marks243).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces243 marked243 darts243
      marks243 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed243 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 20 =>
        graph243.Adj ⟨12 + i.val,by omega⟩ v)).card) = [7, 5, 5, 7, 7, 5, 5, 5] := by
  decide +kernel

theorem interior243 : ∀ i : Fin 8,
    (⟨12 + i.val,by omega⟩ : Fin 20) ∉ boundary243 := by decide +kernel


def marked253 (x y : Fin 21) : Prop :=
  (x=13 ∧ y=16) ∨ (x=16 ∧ y=13)
instance (x y) : Decidable (marked253 x y) := by unfold marked253; infer_instance

theorem marks253 : ∀ d : Fin 94,
    marked253 (vertex253 d) (vertex253 (table253.map.edge d)) ↔
      d ∈ table253.map.insertE darts253 := by decide +kernel

theorem source253 (et : List Color) :
    (cfmap selected253).map.CcRingTrace (cfcontract selected253)
      (cfring selected253).reverse et ↔
      ContractTrace graph253 marked253 boundary253.reverse et := by
  rw [contractTrace253]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces253 marked253 darts253
      marks253).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces253 marked253 darts253
      marks253 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed253 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 21 =>
        graph253.Adj ⟨13 + i.val,by omega⟩ v)).card) = [7, 5, 6, 7, 7, 5, 5, 5] := by
  decide +kernel

theorem interior253 : ∀ i : Fin 8,
    (⟨13 + i.val,by omega⟩ : Fin 21) ∉ boundary253 := by decide +kernel


def marked422 (x y : Fin 20) : Prop :=
  (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked422 x y) := by unfold marked422; infer_instance

theorem marks422 : ∀ d : Fin 90,
    marked422 (vertex422 d) (vertex422 (table422.map.edge d)) ↔
      d ∈ table422.map.insertE darts422 := by decide +kernel

theorem source422 (et : List Color) :
    (cfmap selected422).map.CcRingTrace (cfcontract selected422)
      (cfring selected422).reverse et ↔
      ContractTrace graph422 marked422 boundary422.reverse et := by
  rw [contractTrace422]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces422 marked422 darts422
      marks422).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces422 marked422 darts422
      marks422 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed422 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 20 =>
        graph422.Adj ⟨12 + i.val,by omega⟩ v)).card) = [7, 5, 5, 8, 6, 5, 5, 5] := by
  decide +kernel

theorem interior422 : ∀ i : Fin 8,
    (⟨12 + i.val,by omega⟩ : Fin 20) ∉ boundary422 := by decide +kernel


def marked449 (x y : Fin 21) : Prop :=
  (x=13 ∧ y=16) ∨ (x=16 ∧ y=13)
instance (x y) : Decidable (marked449 x y) := by unfold marked449; infer_instance

theorem marks449 : ∀ d : Fin 94,
    marked449 (vertex449 d) (vertex449 (table449.map.edge d)) ↔
      d ∈ table449.map.insertE darts449 := by decide +kernel

theorem source449 (et : List Color) :
    (cfmap selected449).map.CcRingTrace (cfcontract selected449)
      (cfring selected449).reverse et ↔
      ContractTrace graph449 marked449 boundary449.reverse et := by
  rw [contractTrace449]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces449 marked449 darts449
      marks449).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces449 marked449 darts449
      marks449 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed449 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 21 =>
        graph449.Adj ⟨13 + i.val,by omega⟩ v)).card) = [7, 5, 6, 8, 6, 5, 5, 5] := by
  decide +kernel

theorem interior449 : ∀ i : Fin 8,
    (⟨13 + i.val,by omega⟩ : Fin 21) ∉ boundary449 := by decide +kernel


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def relabel243_253 : Fin 21 ≃ Fin 21 where
  toFun := ConfigurationTable.lookup "ABCDEFGHIKLMNOPQRSTUJ"
  invFun := ConfigurationTable.lookup "ABCDEFGHIUJKLMNOPQRST"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion243_253 : (subdivide graph243 9 8 14) ≃g graph253 where
  toEquiv := (finSuccEquiv' (20 : Fin 21)).symm.trans relabel243_253
  map_rel_iff' := by decide +kernel

theorem triangle243_253 :
    (28 : Fin 90) ∈ ring243 ∧ table243.map.edge 28 = 29 ∧
      IsCyclicChain (fun x y => y = table243.map.node x) [29, 39, 30] ∧
      [29, 39, 30].map vertex243 = [8, 14, 9] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks243_253 : ∀ x y : Option (Fin 20),
    lifted marked243 x y ↔ marked253 (insertion243_253 x) (insertion243_253 y) := by
  decide +kernel

def tail243_253 : List (Fin 20) := [7, 6, 5, 4, 3, 2, 1, 0, 11, 10]

theorem lower243_253 : boundary243.reverse.rotate 2 =
    9 :: 8 :: tail243_253 := by decide +kernel

theorem upper243_253 :
    ((BoundaryTriangleRepair.ports (9 : Fin 20) 8 tail243_253).map
      insertion243_253).rotate 3 = boundary253.reverse := by
  decide +kernel

theorem descend243_253
    (repair : RepairsContract graph253 marked253 boundary253.reverse) :
    RepairsContract graph243 marked243 boundary243.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower243_253]
  apply descent graph243 marked243 9 8 14 tail243_253
    (by decide +kernel) (by decide +kernel)
  exact transport insertion243_253
    (lifted marked243) marked253 marks243_253
    _ _ 3 upper243_253 repair


def relabel422_449 : Fin 21 ≃ Fin 21 where
  toFun := ConfigurationTable.lookup "ABCDEFGHIKLMNOPQRSTUJ"
  invFun := ConfigurationTable.lookup "ABCDEFGHIUJKLMNOPQRST"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion422_449 : (subdivide graph422 9 8 14) ≃g graph449 where
  toEquiv := (finSuccEquiv' (20 : Fin 21)).symm.trans relabel422_449
  map_rel_iff' := by decide +kernel

theorem triangle422_449 :
    (59 : Fin 90) ∈ ring422 ∧ table422.map.edge 59 = 58 ∧
      IsCyclicChain (fun x y => y = table422.map.node x) [58, 57, 60] ∧
      [58, 57, 60].map vertex422 = [8, 14, 9] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks422_449 : ∀ x y : Option (Fin 20),
    lifted marked422 x y ↔ marked449 (insertion422_449 x) (insertion422_449 y) := by
  decide +kernel

def tail422_449 : List (Fin 20) := [7, 6, 5, 4, 3, 2, 1, 0, 11, 10]

theorem lower422_449 : boundary422.reverse.rotate 11 =
    9 :: 8 :: tail422_449 := by decide +kernel

theorem upper422_449 :
    ((BoundaryTriangleRepair.ports (9 : Fin 20) 8 tail422_449).map
      insertion422_449).reverse.rotate 8 = boundary449.reverse := by
  decide +kernel

theorem descend422_449
    (repair : RepairsContract graph449 marked449 boundary449.reverse) :
    RepairsContract graph422 marked422 boundary422.reverse := by
  apply rotate_back _ _ _ 11
  rw [lower422_449]
  apply descent graph422 marked422 9 8 14 tail422_449
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion422_449
    (lifted marked422) marked449 marks422_449
    _ _ 8 upper422_449 repair


theorem base253 : CfReducible selected253 := by
  change CfReducible cf253
  exact Bulk.Hyb252.reducible 252 (by decide) (by decide)

theorem repair253 : RepairsContract graph253 marked253 boundary253.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base253.coclosure et ((source253 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace253 es).mp hs,ho⟩


theorem base449 : CfReducible selected449 := by
  change CfReducible cf449
  exact Bulk.Hyb448.reducible 448 (by decide) (by decide)

theorem repair449 : RepairsContract graph449 marked449 boundary449.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base449.coclosure et ((source449 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace449 es).mp hs,ho⟩


theorem repair243 : RepairsContract graph243 marked243 boundary243.reverse :=
  descend243_253 repair253

theorem reducible243 : CfReducible selected243 := by
  refine ⟨valid243,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair243 et ((source243 et).mp ht) outside closed start
  exact ⟨es,(ringTrace243 es).mpr hs,ho⟩


theorem repair422 : RepairsContract graph422 marked422 boundary422.reverse :=
  descend422_449 repair449

theorem reducible422 : CfReducible selected422 := by
  refine ⟨valid422,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair422 et ((source422 et).mp ht) outside closed start
  exact ⟨es,(ringTrace422 es).mpr hs,ho⟩


end FourColor.R184DegreeRepair
