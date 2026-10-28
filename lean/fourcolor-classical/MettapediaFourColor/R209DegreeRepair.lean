import MettapediaFourColor.R209DegreeInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Grp14_19

/-!
# Prescribed-degree sharing on the R209 embedded core

2 native members inherit 1 retained generator repairs through
boundary-triangle operations. The exact graphs, selected edges and ordered
boundary use one complete field and one shared exterior at each operation.
All lower independent original repair certificates are excluded by the audit.
-/

namespace FourColor.R209DegreeRepair

open Color R209DegreeInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked472 (x y : Fin 22) : Prop :=
  (x=4 ∧ y=17) ∨ (x=17 ∧ y=4) ∨
  (x=13 ∧ y=16) ∨ (x=16 ∧ y=13) ∨
  (x=17 ∧ y=18) ∨ (x=18 ∧ y=17)
instance (x y) : Decidable (marked472 x y) := by unfold marked472; infer_instance

theorem marks472 : ∀ d : Fin 100,
    marked472 (vertex472 d) (vertex472 (table472.map.edge d)) ↔
      d ∈ table472.map.insertE darts472 := by decide +kernel

theorem source472 (et : List Color) :
    (cfmap selected472).map.CcRingTrace (cfcontract selected472)
      (cfring selected472).reverse et ↔
      ContractTrace graph472 marked472 boundary472.reverse et := by
  rw [contractTrace472]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces472 marked472 darts472
      marks472).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces472 marked472 darts472
      marks472 k,hk⟩

/-- Count the actual neighbours of each of the 9 interior vertices. -/
theorem prescribed472 :
    (List.finRange 9).map (fun i =>
      (Finset.univ.filter (fun v : Fin 22 =>
        graph472.Adj ⟨13 + i.val,by omega⟩ v)).card) = [7, 6, 6, 5, 8, 5, 5, 5, 5] := by
  decide +kernel

theorem interior472 : ∀ i : Fin 9,
    (⟨13 + i.val,by omega⟩ : Fin 22) ∉ boundary472 := by decide +kernel


def marked526 (x y : Fin 22) : Prop :=
  (x=4 ∧ y=17) ∨ (x=17 ∧ y=4) ∨
  (x=13 ∧ y=16) ∨ (x=16 ∧ y=13) ∨
  (x=17 ∧ y=18) ∨ (x=18 ∧ y=17)
instance (x y) : Decidable (marked526 x y) := by unfold marked526; infer_instance

theorem marks526 : ∀ d : Fin 100,
    marked526 (vertex526 d) (vertex526 (table526.map.edge d)) ↔
      d ∈ table526.map.insertE darts526 := by decide +kernel

theorem source526 (et : List Color) :
    (cfmap selected526).map.CcRingTrace (cfcontract selected526)
      (cfring selected526).reverse et ↔
      ContractTrace graph526 marked526 boundary526.reverse et := by
  rw [contractTrace526]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces526 marked526 darts526
      marks526).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces526 marked526 darts526
      marks526 k,hk⟩

/-- Count the actual neighbours of each of the 9 interior vertices. -/
theorem prescribed526 :
    (List.finRange 9).map (fun i =>
      (Finset.univ.filter (fun v : Fin 22 =>
        graph526.Adj ⟨13 + i.val,by omega⟩ v)).card) = [7, 5, 7, 5, 8, 5, 5, 5, 5] := by
  decide +kernel

theorem interior526 : ∀ i : Fin 9,
    (⟨13 + i.val,by omega⟩ : Fin 22) ∉ boundary526 := by decide +kernel


def marked533 (x y : Fin 23) : Prop :=
  (x=4 ∧ y=18) ∨ (x=18 ∧ y=4) ∨
  (x=14 ∧ y=17) ∨ (x=17 ∧ y=14) ∨
  (x=18 ∧ y=19) ∨ (x=19 ∧ y=18)
instance (x y) : Decidable (marked533 x y) := by unfold marked533; infer_instance

theorem marks533 : ∀ d : Fin 104,
    marked533 (vertex533 d) (vertex533 (table533.map.edge d)) ↔
      d ∈ table533.map.insertE darts533 := by decide +kernel

theorem source533 (et : List Color) :
    (cfmap selected533).map.CcRingTrace (cfcontract selected533)
      (cfring selected533).reverse et ↔
      ContractTrace graph533 marked533 boundary533.reverse et := by
  rw [contractTrace533]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces533 marked533 darts533
      marks533).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces533 marked533 darts533
      marks533 k,hk⟩

/-- Count the actual neighbours of each of the 9 interior vertices. -/
theorem prescribed533 :
    (List.finRange 9).map (fun i =>
      (Finset.univ.filter (fun v : Fin 23 =>
        graph533.Adj ⟨14 + i.val,by omega⟩ v)).card) = [7, 6, 7, 5, 8, 5, 5, 5, 5] := by
  decide +kernel

theorem interior533 : ∀ i : Fin 9,
    (⟨14 + i.val,by omega⟩ : Fin 23) ∉ boundary533 := by decide +kernel


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def relabel472_533 : Fin 23 ≃ Fin 23 where
  toFun := ConfigurationTable.lookup "ABCDEFGHJKLMNOPQRSTUVWI"
  invFun := ConfigurationTable.lookup "ABCDEFGHWIJKLMNOPQRSTUV"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion472_533 : (subdivide graph472 7 8 15) ≃g graph533 where
  toEquiv := (finSuccEquiv' (22 : Fin 23)).symm.trans relabel472_533
  map_rel_iff' := by decide +kernel

theorem triangle472_533 :
    (27 : Fin 100) ∈ ring472 ∧ table472.map.edge 27 = 26 ∧
      IsCyclicChain (fun x y => y = table472.map.node x) [26, 25, 28] ∧
      [26, 25, 28].map vertex472 = [8, 15, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks472_533 : ∀ x y : Option (Fin 22),
    lifted marked472 x y ↔ marked533 (insertion472_533 x) (insertion472_533 y) := by
  decide +kernel

def tail472_533 : List (Fin 22) := [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6]

theorem lower472_533 : boundary472.reverse.rotate 10 =
    7 :: 8 :: tail472_533 := by decide +kernel

theorem upper472_533 :
    ((BoundaryTriangleRepair.ports (7 : Fin 22) 8 tail472_533).map
      insertion472_533).rotate 4 = boundary533.reverse := by
  decide +kernel

theorem descend472_533
    (repair : RepairsContract graph533 marked533 boundary533.reverse) :
    RepairsContract graph472 marked472 boundary472.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower472_533]
  apply descent graph472 marked472 7 8 15 tail472_533
    (by decide +kernel) (by decide +kernel)
  exact transport insertion472_533
    (lifted marked472) marked533 marks472_533
    _ _ 4 upper472_533 repair


def relabel526_533 : Fin 23 ≃ Fin 23 where
  toFun := ConfigurationTable.lookup "ABCDEFGHIJKLNOPQRSTUVWM"
  invFun := ConfigurationTable.lookup "ABCDEFGHIJKLWMNOPQRSTUV"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion526_533 : (subdivide graph526 12 11 14) ≃g graph533 where
  toEquiv := (finSuccEquiv' (22 : Fin 23)).symm.trans relabel526_533
  map_rel_iff' := by decide +kernel

theorem triangle526_533 :
    (47 : Fin 100) ∈ ring526 ∧ table526.map.edge 47 = 46 ∧
      IsCyclicChain (fun x y => y = table526.map.node x) [46, 45, 48] ∧
      [46, 45, 48].map vertex526 = [11, 14, 12] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks526_533 : ∀ x y : Option (Fin 22),
    lifted marked526 x y ↔ marked533 (insertion526_533 x) (insertion526_533 y) := by
  decide +kernel

def tail526_533 : List (Fin 22) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

theorem lower526_533 : boundary526.reverse.rotate 12 =
    12 :: 11 :: tail526_533 := by decide +kernel

theorem upper526_533 :
    ((BoundaryTriangleRepair.ports (12 : Fin 22) 11 tail526_533).map
      insertion526_533).reverse.rotate 11 = boundary533.reverse := by
  decide +kernel

theorem descend526_533
    (repair : RepairsContract graph533 marked533 boundary533.reverse) :
    RepairsContract graph526 marked526 boundary526.reverse := by
  apply rotate_back _ _ _ 12
  rw [lower526_533]
  apply descent graph526 marked526 12 11 14 tail526_533
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion526_533
    (lifted marked526) marked533 marks526_533
    _ _ 11 upper526_533 repair


theorem base533 : CfReducible selected533 := by
  change CfReducible cf533
  exact Bulk.Cfg532.reducible 532 (by decide) (by decide)

theorem repair533 : RepairsContract graph533 marked533 boundary533.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base533.coclosure et ((source533 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace533 es).mp hs,ho⟩


theorem repair472 : RepairsContract graph472 marked472 boundary472.reverse :=
  descend472_533 repair533

theorem reducible472 : CfReducible selected472 := by
  refine ⟨valid472,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair472 et ((source472 et).mp ht) outside closed start
  exact ⟨es,(ringTrace472 es).mpr hs,ho⟩


theorem repair526 : RepairsContract graph526 marked526 boundary526.reverse :=
  descend526_533 repair533

theorem reducible526 : CfReducible selected526 := by
  refine ⟨valid526,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair526 et ((source526 et).mp ht) outside closed start
  exact ⟨es,(ringTrace526 es).mpr hs,ho⟩


end FourColor.R209DegreeRepair
