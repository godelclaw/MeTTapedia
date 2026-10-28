import MettapediaFourColor.SkeletonRectangleInputs
import MettapediaFourColor.ConfigurationContractRepair
import FourColor.Bulk.Cfg.Hyb447

/-!
# One retained contraction serves four degree assignments

The two boundary ears can be deleted independently. Every descent retains
one complete contracted assignment and the same exterior relation. R405,
R415 and R421 use the contract of R448 rather than their published reducer.
The four geometric arrows are checked on the actual reference maps.
-/

namespace FourColor.SkeletonRectangleRepair

open Color SkeletonRectangleInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked405 (x y : Fin 19) : Prop := (x=11 ∧ y=15) ∨ (x=15 ∧ y=11)
instance (x y) : Decidable (marked405 x y) := by unfold marked405; infer_instance

theorem marks405 : ∀ d : Fin 86,
    marked405 (vertex405 d) (vertex405 (table405.map.edge d)) ↔
      d ∈ table405.map.insertE darts405 := by decide +kernel

theorem source405 (et : List Color) :
    (cfmap selected405).map.CcRingTrace (cfcontract selected405)
      (cfring selected405).reverse et ↔
      ContractTrace graph405 marked405 boundary405.reverse et := by
  rw [contractTrace405]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces405 marked405 darts405
      marks405).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces405 marked405 darts405
      marks405 k,hk⟩


def marked415 (x y : Fin 20) : Prop := (x=12 ∧ y=16) ∨ (x=16 ∧ y=12)
instance (x y) : Decidable (marked415 x y) := by unfold marked415; infer_instance

theorem marks415 : ∀ d : Fin 90,
    marked415 (vertex415 d) (vertex415 (table415.map.edge d)) ↔
      d ∈ table415.map.insertE darts415 := by decide +kernel

theorem source415 (et : List Color) :
    (cfmap selected415).map.CcRingTrace (cfcontract selected415)
      (cfring selected415).reverse et ↔
      ContractTrace graph415 marked415 boundary415.reverse et := by
  rw [contractTrace415]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces415 marked415 darts415
      marks415).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces415 marked415 darts415
      marks415 k,hk⟩


def marked421 (x y : Fin 20) : Prop := (x=12 ∧ y=16) ∨ (x=16 ∧ y=12)
instance (x y) : Decidable (marked421 x y) := by unfold marked421; infer_instance

theorem marks421 : ∀ d : Fin 90,
    marked421 (vertex421 d) (vertex421 (table421.map.edge d)) ↔
      d ∈ table421.map.insertE darts421 := by decide +kernel

theorem source421 (et : List Color) :
    (cfmap selected421).map.CcRingTrace (cfcontract selected421)
      (cfring selected421).reverse et ↔
      ContractTrace graph421 marked421 boundary421.reverse et := by
  rw [contractTrace421]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces421 marked421 darts421
      marks421).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces421 marked421 darts421
      marks421 k,hk⟩


def marked448 (x y : Fin 21) : Prop := (x=13 ∧ y=17) ∨ (x=17 ∧ y=13)
instance (x y) : Decidable (marked448 x y) := by unfold marked448; infer_instance

theorem marks448 : ∀ d : Fin 94,
    marked448 (vertex448 d) (vertex448 (table448.map.edge d)) ↔
      d ∈ table448.map.insertE darts448 := by decide +kernel

theorem source448 (et : List Color) :
    (cfmap selected448).map.CcRingTrace (cfcontract selected448)
      (cfring selected448).reverse et ↔
      ContractTrace graph448 marked448 boundary448.reverse et := by
  rw [contractTrace448]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces448 marked448 darts448
      marks448).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces448 marked448 darts448
      marks448 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


/-- The inserted vertex is at its actual boundary position. -/
def insertion405_415 : (subdivide graph405 5 4 17) ≃g graph415 where
  toEquiv := (finSuccEquiv' (5 : Fin 20)).symm
  map_rel_iff' := by decide +kernel

theorem triangle405_415 :
    (61 : Fin 86) ∈ ring405 ∧ table405.map.edge 61 = 60 ∧
      IsCyclicChain (fun x y => y = table405.map.node x) [60, 59, 62] ∧
      [60, 59, 62].map vertex405 = [4, 17, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks405_415 : ∀ x y : Option (Fin 19),
    lifted marked405 x y ↔ marked415 (insertion405_415 x) (insertion405_415 y) := by
  decide +kernel

def tail405_415 : List (Fin 19) := [3, 2, 1, 0, 10, 9, 8, 7, 6]

theorem lower405_415 : boundary405.reverse.rotate 6 =
    5 :: 4 :: tail405_415 := by decide +kernel

theorem upper405_415 :
    ((BoundaryTriangleRepair.ports (5 : Fin 19) 4 tail405_415).map
      insertion405_415).rotate 6 = boundary415.reverse := by decide +kernel

/-- A single ear deletion shares the complete contract and exterior. -/
theorem descend405_415
    (repair : RepairsContract graph415 marked415 boundary415.reverse) :
    RepairsContract graph405 marked405 boundary405.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower405_415]
  apply descent graph405 marked405 5 4 17 tail405_415
    (by decide +kernel) (by decide +kernel)
  exact transport insertion405_415 (lifted marked405) marked415 marks405_415
    _ _ 6 upper405_415 repair


/-- The inserted vertex is at its actual boundary position. -/
def insertion405_421 : (subdivide graph405 6 5 14) ≃g graph421 where
  toEquiv := (finSuccEquiv' (6 : Fin 20)).symm
  map_rel_iff' := by decide +kernel

theorem triangle405_421 :
    (46 : Fin 86) ∈ ring405 ∧ table405.map.edge 46 = 47 ∧
      IsCyclicChain (fun x y => y = table405.map.node x) [47, 67, 48] ∧
      [47, 67, 48].map vertex405 = [5, 14, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks405_421 : ∀ x y : Option (Fin 19),
    lifted marked405 x y ↔ marked421 (insertion405_421 x) (insertion405_421 y) := by
  decide +kernel

def tail405_421 : List (Fin 19) := [4, 3, 2, 1, 0, 10, 9, 8, 7]

theorem lower405_421 : boundary405.reverse.rotate 5 =
    6 :: 5 :: tail405_421 := by decide +kernel

theorem upper405_421 :
    ((BoundaryTriangleRepair.ports (6 : Fin 19) 5 tail405_421).map
      insertion405_421).rotate 7 = boundary421.reverse := by decide +kernel

/-- A single ear deletion shares the complete contract and exterior. -/
theorem descend405_421
    (repair : RepairsContract graph421 marked421 boundary421.reverse) :
    RepairsContract graph405 marked405 boundary405.reverse := by
  apply rotate_back _ _ _ 5
  rw [lower405_421]
  apply descent graph405 marked405 6 5 14 tail405_421
    (by decide +kernel) (by decide +kernel)
  exact transport insertion405_421 (lifted marked405) marked421 marks405_421
    _ _ 7 upper405_421 repair


/-- The inserted vertex is at its actual boundary position. -/
def insertion415_448 : (subdivide graph415 7 6 15) ≃g graph448 where
  toEquiv := (finSuccEquiv' (7 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle415_448 :
    (56 : Fin 90) ∈ ring415 ∧ table415.map.edge 56 = 57 ∧
      IsCyclicChain (fun x y => y = table415.map.node x) [57, 71, 58] ∧
      [57, 71, 58].map vertex415 = [6, 15, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks415_448 : ∀ x y : Option (Fin 20),
    lifted marked415 x y ↔ marked448 (insertion415_448 x) (insertion415_448 y) := by
  decide +kernel

def tail415_448 : List (Fin 20) := [5, 4, 3, 2, 1, 0, 11, 10, 9, 8]

theorem lower415_448 : boundary415.reverse.rotate 5 =
    7 :: 6 :: tail415_448 := by decide +kernel

theorem upper415_448 :
    ((BoundaryTriangleRepair.ports (7 : Fin 20) 6 tail415_448).map
      insertion415_448).rotate 8 = boundary448.reverse := by decide +kernel

/-- A single ear deletion shares the complete contract and exterior. -/
theorem descend415_448
    (repair : RepairsContract graph448 marked448 boundary448.reverse) :
    RepairsContract graph415 marked415 boundary415.reverse := by
  apply rotate_back _ _ _ 5
  rw [lower415_448]
  apply descent graph415 marked415 7 6 15 tail415_448
    (by decide +kernel) (by decide +kernel)
  exact transport insertion415_448 (lifted marked415) marked448 marks415_448
    _ _ 8 upper415_448 repair


/-- The inserted vertex is at its actual boundary position. -/
def insertion421_448 : (subdivide graph421 5 4 18) ≃g graph448 where
  toEquiv := (finSuccEquiv' (5 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle421_448 :
    (65 : Fin 90) ∈ ring421 ∧ table421.map.edge 65 = 64 ∧
      IsCyclicChain (fun x y => y = table421.map.node x) [64, 63, 70] ∧
      [64, 63, 70].map vertex421 = [4, 18, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks421_448 : ∀ x y : Option (Fin 20),
    lifted marked421 x y ↔ marked448 (insertion421_448 x) (insertion421_448 y) := by
  decide +kernel

def tail421_448 : List (Fin 20) := [3, 2, 1, 0, 11, 10, 9, 8, 7, 6]

theorem lower421_448 : boundary421.reverse.rotate 7 =
    5 :: 4 :: tail421_448 := by decide +kernel

theorem upper421_448 :
    ((BoundaryTriangleRepair.ports (5 : Fin 20) 4 tail421_448).map
      insertion421_448).rotate 6 = boundary448.reverse := by decide +kernel

/-- A single ear deletion shares the complete contract and exterior. -/
theorem descend421_448
    (repair : RepairsContract graph448 marked448 boundary448.reverse) :
    RepairsContract graph421 marked421 boundary421.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower421_448]
  apply descent graph421 marked421 5 4 18 tail421_448
    (by decide +kernel) (by decide +kernel)
  exact transport insertion421_448 (lifted marked421) marked448 marks421_448
    _ _ 6 upper421_448 repair


theorem base448 : CfReducible selected448 := by
  change CfReducible cf448
  exact Bulk.Hyb447.reducible 447 (by decide) (by decide)

theorem repair448 : RepairsContract graph448 marked448 boundary448.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base448.coclosure et ((source448 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace448 es).mp hs,ho⟩

theorem repair415 : RepairsContract graph415 marked415 boundary415.reverse :=
  descend415_448 repair448

theorem repair421 : RepairsContract graph421 marked421 boundary421.reverse :=
  descend421_448 repair448

/-- The first order of the two independent ear deletions. -/
theorem repair405 : RepairsContract graph405 marked405 boundary405.reverse :=
  descend405_415 repair415

/-- The opposite order gives the same contract-repair statement. -/
theorem repair405_other_order :
    RepairsContract graph405 marked405 boundary405.reverse :=
  descend405_421 repair421


/-- Alternate contraction reducibility, without the original R405 repair. -/
theorem reducible405 : CfReducible selected405 := by
  refine ⟨valid405,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair405 et ((source405 et).mp ht) outside closed start
  exact ⟨es,(ringTrace405 es).mpr hs,ho⟩


/-- Alternate contraction reducibility, without the original R415 repair. -/
theorem reducible415 : CfReducible selected415 := by
  refine ⟨valid415,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair415 et ((source415 et).mp ht) outside closed start
  exact ⟨es,(ringTrace415 es).mpr hs,ho⟩


/-- Alternate contraction reducibility, without the original R421 repair. -/
theorem reducible421 : CfReducible selected421 := by
  refine ⟨valid421,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair421 et ((source421 et).mp ht) outside closed start
  exact ⟨es,(ringTrace421 es).mpr hs,ho⟩


end FourColor.SkeletonRectangleRepair
