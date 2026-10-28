import MettapediaFourColor.R150DegreeInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Grp13_16
import FourColor.Bulk.Cfg.Hyb612

/-!
# Prescribed-degree sharing on the R150 embedded core

2 native members inherit 2 retained generator repairs through
boundary-triangle operations. The exact graphs, selected edges and ordered
boundary use one complete field and one shared exterior at each operation.
All lower independent original repair certificates are excluded by the audit.
-/

namespace FourColor.R150DegreeRepair

open Color R150DegreeInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked589 (x y : Fin 21) : Prop :=
  (x=5 ∧ y=16) ∨ (x=16 ∧ y=5) ∨
  (x=7 ∧ y=16) ∨ (x=16 ∧ y=7) ∨
  (x=13 ∧ y=16) ∨ (x=16 ∧ y=13)
instance (x y) : Decidable (marked589 x y) := by unfold marked589; infer_instance

theorem marks589 : ∀ d : Fin 94,
    marked589 (vertex589 d) (vertex589 (table589.map.edge d)) ↔
      d ∈ table589.map.insertE darts589 := by decide +kernel

theorem source589 (et : List Color) :
    (cfmap selected589).map.CcRingTrace (cfcontract selected589)
      (cfring selected589).reverse et ↔
      ContractTrace graph589 marked589 boundary589.reverse et := by
  rw [contractTrace589]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces589 marked589 darts589
      marks589).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces589 marked589 darts589
      marks589 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed589 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 21 =>
        graph589.Adj ⟨13 + i.val,by omega⟩ v)).card) = [9, 5, 6, 6, 5, 6, 5, 5] := by
  decide +kernel

theorem interior589 : ∀ i : Fin 8,
    (⟨13 + i.val,by omega⟩ : Fin 21) ∉ boundary589 := by decide +kernel


def marked599 (x y : Fin 20) : Prop :=
  (x=12 ∧ y=16) ∨ (x=16 ∧ y=12)
instance (x y) : Decidable (marked599 x y) := by unfold marked599; infer_instance

theorem marks599 : ∀ d : Fin 90,
    marked599 (vertex599 d) (vertex599 (table599.map.edge d)) ↔
      d ∈ table599.map.insertE darts599 := by decide +kernel

theorem source599 (et : List Color) :
    (cfmap selected599).map.CcRingTrace (cfcontract selected599)
      (cfring selected599).reverse et ↔
      ContractTrace graph599 marked599 boundary599.reverse et := by
  rw [contractTrace599]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces599 marked599 darts599
      marks599).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces599 marked599 darts599
      marks599 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed599 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 20 =>
        graph599.Adj ⟨12 + i.val,by omega⟩ v)).card) = [9, 5, 5, 5, 5, 7, 5, 5] := by
  decide +kernel

theorem interior599 : ∀ i : Fin 8,
    (⟨12 + i.val,by omega⟩ : Fin 20) ∉ boundary599 := by decide +kernel


def marked604 (x y : Fin 21) : Prop :=
  (x=13 ∧ y=17) ∨ (x=17 ∧ y=13)
instance (x y) : Decidable (marked604 x y) := by unfold marked604; infer_instance

theorem marks604 : ∀ d : Fin 94,
    marked604 (vertex604 d) (vertex604 (table604.map.edge d)) ↔
      d ∈ table604.map.insertE darts604 := by decide +kernel

theorem source604 (et : List Color) :
    (cfmap selected604).map.CcRingTrace (cfcontract selected604)
      (cfring selected604).reverse et ↔
      ContractTrace graph604 marked604 boundary604.reverse et := by
  rw [contractTrace604]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces604 marked604 darts604
      marks604).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces604 marked604 darts604
      marks604 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed604 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 21 =>
        graph604.Adj ⟨13 + i.val,by omega⟩ v)).card) = [9, 5, 6, 5, 5, 7, 5, 5] := by
  decide +kernel

theorem interior604 : ∀ i : Fin 8,
    (⟨13 + i.val,by omega⟩ : Fin 21) ∉ boundary604 := by decide +kernel


def marked613 (x y : Fin 22) : Prop :=
  (x=6 ∧ y=17) ∨ (x=17 ∧ y=6) ∨
  (x=8 ∧ y=17) ∨ (x=17 ∧ y=8) ∨
  (x=14 ∧ y=17) ∨ (x=17 ∧ y=14)
instance (x y) : Decidable (marked613 x y) := by unfold marked613; infer_instance

theorem marks613 : ∀ d : Fin 98,
    marked613 (vertex613 d) (vertex613 (table613.map.edge d)) ↔
      d ∈ table613.map.insertE darts613 := by decide +kernel

theorem source613 (et : List Color) :
    (cfmap selected613).map.CcRingTrace (cfcontract selected613)
      (cfring selected613).reverse et ↔
      ContractTrace graph613 marked613 boundary613.reverse et := by
  rw [contractTrace613]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces613 marked613 darts613
      marks613).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces613 marked613 darts613
      marks613 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed613 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 22 =>
        graph613.Adj ⟨14 + i.val,by omega⟩ v)).card) = [9, 5, 6, 6, 5, 7, 5, 5] := by
  decide +kernel

theorem interior613 : ∀ i : Fin 8,
    (⟨14 + i.val,by omega⟩ : Fin 22) ∉ boundary613 := by decide +kernel


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def relabel589_613 : Fin 22 ≃ Fin 22 where
  toFun := ConfigurationTable.lookup "ABCEFGHIJKLMNOPQRSTUVD"
  invFun := ConfigurationTable.lookup "ABCVDEFGHIJKLMNOPQRSTU"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion589_613 : (subdivide graph589 2 3 18) ≃g graph613 where
  toEquiv := (finSuccEquiv' (21 : Fin 22)).symm.trans relabel589_613
  map_rel_iff' := by decide +kernel

theorem triangle589_613 :
    (57 : Fin 94) ∈ ring589 ∧ table589.map.edge 57 = 56 ∧
      IsCyclicChain (fun x y => y = table589.map.node x) [56, 55, 58] ∧
      [56, 55, 58].map vertex589 = [3, 18, 2] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks589_613 : ∀ x y : Option (Fin 21),
    lifted marked589 x y ↔ marked613 (insertion589_613 x) (insertion589_613 y) := by
  decide +kernel

def tail589_613 : List (Fin 21) := [4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 1]

theorem lower589_613 : boundary589.reverse.rotate 4 =
    2 :: 3 :: tail589_613 := by decide +kernel

theorem upper589_613 :
    ((BoundaryTriangleRepair.ports (2 : Fin 21) 3 tail589_613).map
      insertion589_613).rotate 10 = boundary613.reverse := by
  decide +kernel

theorem descend589_613
    (repair : RepairsContract graph613 marked613 boundary613.reverse) :
    RepairsContract graph589 marked589 boundary589.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower589_613]
  apply descent graph589 marked589 2 3 18 tail589_613
    (by decide +kernel) (by decide +kernel)
  exact transport insertion589_613
    (lifted marked589) marked613 marks589_613
    _ _ 10 upper589_613 repair


def relabel599_604 : Fin 21 ≃ Fin 21 where
  toFun := ConfigurationTable.lookup "ABCDEFGHJKLMNOPQRSTUI"
  invFun := ConfigurationTable.lookup "ABCDEFGHUIJKLMNOPQRST"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion599_604 : (subdivide graph599 7 8 14) ≃g graph604 where
  toEquiv := (finSuccEquiv' (20 : Fin 21)).symm.trans relabel599_604
  map_rel_iff' := by decide +kernel

theorem triangle599_604 :
    (51 : Fin 90) ∈ ring599 ∧ table599.map.edge 51 = 50 ∧
      IsCyclicChain (fun x y => y = table599.map.node x) [50, 49, 56] ∧
      [50, 49, 56].map vertex599 = [8, 14, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks599_604 : ∀ x y : Option (Fin 20),
    lifted marked599 x y ↔ marked604 (insertion599_604 x) (insertion599_604 y) := by
  decide +kernel

def tail599_604 : List (Fin 20) := [9, 10, 11, 0, 1, 2, 3, 4, 5, 6]

theorem lower599_604 : boundary599.reverse.rotate 9 =
    7 :: 8 :: tail599_604 := by decide +kernel

theorem upper599_604 :
    ((BoundaryTriangleRepair.ports (7 : Fin 20) 8 tail599_604).map
      insertion599_604).rotate 4 = boundary604.reverse := by
  decide +kernel

theorem descend599_604
    (repair : RepairsContract graph604 marked604 boundary604.reverse) :
    RepairsContract graph599 marked599 boundary599.reverse := by
  apply rotate_back _ _ _ 9
  rw [lower599_604]
  apply descent graph599 marked599 7 8 14 tail599_604
    (by decide +kernel) (by decide +kernel)
  exact transport insertion599_604
    (lifted marked599) marked604 marks599_604
    _ _ 4 upper599_604 repair


theorem base604 : CfReducible selected604 := by
  change CfReducible cf604
  exact Bulk.Cfg603.reducible 603 (by decide) (by decide)

theorem repair604 : RepairsContract graph604 marked604 boundary604.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base604.coclosure et ((source604 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace604 es).mp hs,ho⟩


theorem base613 : CfReducible selected613 := by
  change CfReducible cf613
  exact Bulk.Hyb612.reducible 612 (by decide) (by decide)

theorem repair613 : RepairsContract graph613 marked613 boundary613.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base613.coclosure et ((source613 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace613 es).mp hs,ho⟩


theorem repair589 : RepairsContract graph589 marked589 boundary589.reverse :=
  descend589_613 repair613

theorem reducible589 : CfReducible selected589 := by
  refine ⟨valid589,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair589 et ((source589 et).mp ht) outside closed start
  exact ⟨es,(ringTrace589 es).mpr hs,ho⟩


theorem repair599 : RepairsContract graph599 marked599 boundary599.reverse :=
  descend599_604 repair604

theorem reducible599 : CfReducible selected599 := by
  refine ⟨valid599,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair599 et ((source599 et).mp ht) outside closed start
  exact ⟨es,(ringTrace599 es).mpr hs,ho⟩


end FourColor.R150DegreeRepair
