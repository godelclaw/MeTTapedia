import MettapediaFourColor.R106DegreeInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Grp14_08

/-!
# Prescribed-degree sharing on the R106 embedded core

1 native members inherit 1 retained generator repairs through
boundary-triangle operations. The exact graphs, selected edges and ordered
boundary use one complete field and one shared exterior at each operation.
All lower independent original repair certificates are excluded by the audit.
-/

namespace FourColor.R106DegreeRepair

open Color R106DegreeInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked210 (x y : Fin 22) : Prop :=
  (x=0 ∧ y=13) ∨ (x=13 ∧ y=0) ∨
  (x=11 ∧ y=13) ∨ (x=13 ∧ y=11) ∨
  (x=13 ∧ y=16) ∨ (x=16 ∧ y=13) ∨
  (x=17 ∧ y=19) ∨ (x=19 ∧ y=17)
instance (x y) : Decidable (marked210 x y) := by unfold marked210; infer_instance

theorem marks210 : ∀ d : Fin 100,
    marked210 (vertex210 d) (vertex210 (table210.map.edge d)) ↔
      d ∈ table210.map.insertE darts210 := by decide +kernel

theorem source210 (et : List Color) :
    (cfmap selected210).map.CcRingTrace (cfcontract selected210)
      (cfring selected210).reverse et ↔
      ContractTrace graph210 marked210 boundary210.reverse et := by
  rw [contractTrace210]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces210 marked210 darts210
      marks210).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces210 marked210 darts210
      marks210 k,hk⟩

/-- Count the actual neighbours of each of the 9 interior vertices. -/
theorem prescribed210 :
    (List.finRange 9).map (fun i =>
      (Finset.univ.filter (fun v : Fin 22 =>
        graph210.Adj ⟨13 + i.val,by omega⟩ v)).card) = [7, 6, 5, 6, 7, 5, 5, 5, 6] := by
  decide +kernel

theorem interior210 : ∀ i : Fin 9,
    (⟨13 + i.val,by omega⟩ : Fin 22) ∉ boundary210 := by decide +kernel


def marked297 (x y : Fin 23) : Prop :=
  (x=0 ∧ y=14) ∨ (x=14 ∧ y=0) ∨
  (x=12 ∧ y=14) ∨ (x=14 ∧ y=12) ∨
  (x=14 ∧ y=17) ∨ (x=17 ∧ y=14) ∨
  (x=18 ∧ y=20) ∨ (x=20 ∧ y=18)
instance (x y) : Decidable (marked297 x y) := by unfold marked297; infer_instance

theorem marks297 : ∀ d : Fin 104,
    marked297 (vertex297 d) (vertex297 (table297.map.edge d)) ↔
      d ∈ table297.map.insertE darts297 := by decide +kernel

theorem source297 (et : List Color) :
    (cfmap selected297).map.CcRingTrace (cfcontract selected297)
      (cfring selected297).reverse et ↔
      ContractTrace graph297 marked297 boundary297.reverse et := by
  rw [contractTrace297]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces297 marked297 darts297
      marks297).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces297 marked297 darts297
      marks297 k,hk⟩

/-- Count the actual neighbours of each of the 9 interior vertices. -/
theorem prescribed297 :
    (List.finRange 9).map (fun i =>
      (Finset.univ.filter (fun v : Fin 23 =>
        graph297.Adj ⟨14 + i.val,by omega⟩ v)).card) = [7, 6, 5, 7, 7, 5, 5, 5, 6] := by
  decide +kernel

theorem interior297 : ∀ i : Fin 9,
    (⟨14 + i.val,by omega⟩ : Fin 23) ∉ boundary297 := by decide +kernel


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def relabel210_297 : Fin 23 ≃ Fin 23 where
  toFun := ConfigurationTable.lookup "ABCDEFGIJKLMNOPQRSTUVWH"
  invFun := ConfigurationTable.lookup "ABCDEFGWHIJKLMNOPQRSTUV"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion210_297 : (subdivide graph210 6 7 16) ≃g graph297 where
  toEquiv := (finSuccEquiv' (22 : Fin 23)).symm.trans relabel210_297
  map_rel_iff' := by decide +kernel

theorem triangle210_297 :
    (58 : Fin 100) ∈ ring210 ∧ table210.map.edge 58 = 59 ∧
      IsCyclicChain (fun x y => y = table210.map.node x) [59, 69, 60] ∧
      [59, 69, 60].map vertex210 = [7, 16, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks210_297 : ∀ x y : Option (Fin 22),
    lifted marked210 x y ↔ marked297 (insertion210_297 x) (insertion210_297 y) := by
  decide +kernel

def tail210_297 : List (Fin 22) := [8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5]

theorem lower210_297 : boundary210.reverse.rotate 5 =
    6 :: 7 :: tail210_297 := by decide +kernel

theorem upper210_297 :
    ((BoundaryTriangleRepair.ports (6 : Fin 22) 7 tail210_297).map
      insertion210_297).reverse.rotate 9 = boundary297.reverse := by
  decide +kernel

theorem descend210_297
    (repair : RepairsContract graph297 marked297 boundary297.reverse) :
    RepairsContract graph210 marked210 boundary210.reverse := by
  apply rotate_back _ _ _ 5
  rw [lower210_297]
  apply descent graph210 marked210 6 7 16 tail210_297
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion210_297
    (lifted marked210) marked297 marks210_297
    _ _ 9 upper210_297 repair


theorem base297 : CfReducible selected297 := by
  change CfReducible cf297
  exact Bulk.Cfg296.reducible 296 (by decide) (by decide)

theorem repair297 : RepairsContract graph297 marked297 boundary297.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base297.coclosure et ((source297 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace297 es).mp hs,ho⟩


theorem repair210 : RepairsContract graph210 marked210 boundary210.reverse :=
  descend210_297 repair297

theorem reducible210 : CfReducible selected210 := by
  refine ⟨valid210,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair210 et ((source210 et).mp ht) outside closed start
  exact ⟨es,(ringTrace210 es).mpr hs,ho⟩


end FourColor.R106DegreeRepair
