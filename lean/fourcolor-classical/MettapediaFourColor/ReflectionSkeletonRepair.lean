import MettapediaFourColor.ReflectionSkeletonInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.SkeletonFifthRepair
import MettapediaFourColor.SkeletonGeneratorRepair
import MettapediaFourColor.SkeletonSecondRepair
import MettapediaFourColor.SkeletonThirdRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Hyb445
import FourColor.Bulk.Cfg.Hyb467

/-!
# Shared native contraction repairs inside one skeleton

Each lower member is obtained from a retained reference member by deleting
one actual boundary triangle. Selected edges include all contracted exterior
attachments, not only internal edges. One complete assignment, ordered ring
and common exterior are retained at every descent.

This applies the same graph-operation law; it does not assume numerical
degree monotonicity or classify arbitrary attachments by interior shape.
-/

namespace FourColor.ReflectionSkeletonRepair

open Color ReflectionSkeletonInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked018 (x y : Fin 18) : Prop := (x=11 ∧ y=16) ∨ (x=16 ∧ y=11)
instance (x y) : Decidable (marked018 x y) := by unfold marked018; infer_instance

theorem marks018 : ∀ d : Fin 80,
    marked018 (vertex018 d) (vertex018 (table018.map.edge d)) ↔
      d ∈ table018.map.insertE darts018 := by decide +kernel

theorem source018 (et : List Color) :
    (cfmap selected018).map.CcRingTrace (cfcontract selected018)
      (cfring selected018).reverse et ↔
      ContractTrace graph018 marked018 boundary018.reverse et := by
  rw [contractTrace018]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces018 marked018 darts018
      marks018).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces018 marked018 darts018
      marks018 k,hk⟩


def marked051 (x y : Fin 18) : Prop := (x=11 ∧ y=16) ∨ (x=16 ∧ y=11)
instance (x y) : Decidable (marked051 x y) := by unfold marked051; infer_instance

theorem marks051 : ∀ d : Fin 80,
    marked051 (vertex051 d) (vertex051 (table051.map.edge d)) ↔
      d ∈ table051.map.insertE darts051 := by decide +kernel

theorem source051 (et : List Color) :
    (cfmap selected051).map.CcRingTrace (cfcontract selected051)
      (cfring selected051).reverse et ↔
      ContractTrace graph051 marked051 boundary051.reverse et := by
  rw [contractTrace051]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces051 marked051 darts051
      marks051).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces051 marked051 darts051
      marks051 k,hk⟩


abbrev marked073 := SkeletonSecondRepair.marked073
theorem repair073 : RepairsContract graph073 marked073 boundary073.reverse :=
  SkeletonSecondRepair.repair073


def marked084 (x y : Fin 20) : Prop := (x=12 ∧ y=13) ∨ (x=13 ∧ y=12)
instance (x y) : Decidable (marked084 x y) := by unfold marked084; infer_instance

theorem marks084 : ∀ d : Fin 90,
    marked084 (vertex084 d) (vertex084 (table084.map.edge d)) ↔
      d ∈ table084.map.insertE darts084 := by decide +kernel

theorem source084 (et : List Color) :
    (cfmap selected084).map.CcRingTrace (cfcontract selected084)
      (cfring selected084).reverse et ↔
      ContractTrace graph084 marked084 boundary084.reverse et := by
  rw [contractTrace084]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces084 marked084 darts084
      marks084).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces084 marked084 darts084
      marks084 k,hk⟩


def marked148 (x y : Fin 20) : Prop := (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked148 x y) := by unfold marked148; infer_instance

theorem marks148 : ∀ d : Fin 90,
    marked148 (vertex148 d) (vertex148 (table148.map.edge d)) ↔
      d ∈ table148.map.insertE darts148 := by decide +kernel

theorem source148 (et : List Color) :
    (cfmap selected148).map.CcRingTrace (cfcontract selected148)
      (cfring selected148).reverse et ↔
      ContractTrace graph148 marked148 boundary148.reverse et := by
  rw [contractTrace148]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces148 marked148 darts148
      marks148).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces148 marked148 darts148
      marks148 k,hk⟩


def marked191 (x y : Fin 21) : Prop := (x=13 ∧ y=19) ∨ (x=19 ∧ y=13)
instance (x y) : Decidable (marked191 x y) := by unfold marked191; infer_instance

theorem marks191 : ∀ d : Fin 94,
    marked191 (vertex191 d) (vertex191 (table191.map.edge d)) ↔
      d ∈ table191.map.insertE darts191 := by decide +kernel

theorem source191 (et : List Color) :
    (cfmap selected191).map.CcRingTrace (cfcontract selected191)
      (cfring selected191).reverse et ↔
      ContractTrace graph191 marked191 boundary191.reverse et := by
  rw [contractTrace191]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces191 marked191 darts191
      marks191).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces191 marked191 darts191
      marks191 k,hk⟩


abbrev marked197 := SkeletonFifthRepair.marked197
theorem repair197 : RepairsContract graph197 marked197 boundary197.reverse :=
  SkeletonFifthRepair.repair197


abbrev marked219 := SkeletonThirdRepair.marked219
theorem repair219 : RepairsContract graph219 marked219 boundary219.reverse :=
  SkeletonThirdRepair.repair219


def marked335 (x y : Fin 18) : Prop :=
  (x=0 ∧ y=11) ∨
  (x=11 ∧ y=0) ∨
  (x=9 ∧ y=11) ∨
  (x=11 ∧ y=9) ∨
  (x=11 ∧ y=15) ∨
  (x=15 ∧ y=11)
instance (x y) : Decidable (marked335 x y) := by unfold marked335; infer_instance

theorem marks335 : ∀ d : Fin 80,
    marked335 (vertex335 d) (vertex335 (table335.map.edge d)) ↔
      d ∈ table335.map.insertE darts335 := by decide +kernel

theorem source335 (et : List Color) :
    (cfmap selected335).map.CcRingTrace (cfcontract selected335)
      (cfring selected335).reverse et ↔
      ContractTrace graph335 marked335 boundary335.reverse et := by
  rw [contractTrace335]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces335 marked335 darts335
      marks335).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces335 marked335 darts335
      marks335 k,hk⟩


def marked370 (x y : Fin 20) : Prop := (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked370 x y) := by unfold marked370; infer_instance

theorem marks370 : ∀ d : Fin 90,
    marked370 (vertex370 d) (vertex370 (table370.map.edge d)) ↔
      d ∈ table370.map.insertE darts370 := by decide +kernel

theorem source370 (et : List Color) :
    (cfmap selected370).map.CcRingTrace (cfcontract selected370)
      (cfring selected370).reverse et ↔
      ContractTrace graph370 marked370 boundary370.reverse et := by
  rw [contractTrace370]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces370 marked370 darts370
      marks370).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces370 marked370 darts370
      marks370 k,hk⟩


abbrev marked410 := SkeletonSecondRepair.marked410
theorem repair410 : RepairsContract graph410 marked410 boundary410.reverse :=
  SkeletonSecondRepair.repair410


def marked418 (x y : Fin 20) : Prop := (x=12 ∧ y=18) ∨ (x=18 ∧ y=12)
instance (x y) : Decidable (marked418 x y) := by unfold marked418; infer_instance

theorem marks418 : ∀ d : Fin 90,
    marked418 (vertex418 d) (vertex418 (table418.map.edge d)) ↔
      d ∈ table418.map.insertE darts418 := by decide +kernel

theorem source418 (et : List Color) :
    (cfmap selected418).map.CcRingTrace (cfcontract selected418)
      (cfring selected418).reverse et ↔
      ContractTrace graph418 marked418 boundary418.reverse et := by
  rw [contractTrace418]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces418 marked418 darts418
      marks418).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces418 marked418 darts418
      marks418 k,hk⟩


def marked446 (x y : Fin 21) : Prop := (x=13 ∧ y=19) ∨ (x=19 ∧ y=13)
instance (x y) : Decidable (marked446 x y) := by unfold marked446; infer_instance

theorem marks446 : ∀ d : Fin 94,
    marked446 (vertex446 d) (vertex446 (table446.map.edge d)) ↔
      d ∈ table446.map.insertE darts446 := by decide +kernel

theorem source446 (et : List Color) :
    (cfmap selected446).map.CcRingTrace (cfcontract selected446)
      (cfring selected446).reverse et ↔
      ContractTrace graph446 marked446 boundary446.reverse et := by
  rw [contractTrace446]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces446 marked446 darts446
      marks446).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces446 marked446 darts446
      marks446 k,hk⟩


abbrev marked455 := SkeletonGeneratorRepair.marked455
theorem repair455 : RepairsContract graph455 marked455 boundary455.reverse :=
  SkeletonGeneratorRepair.repair455


def marked468 (x y : Fin 21) : Prop := (x=13 ∧ y=16) ∨ (x=16 ∧ y=13)
instance (x y) : Decidable (marked468 x y) := by unfold marked468; infer_instance

theorem marks468 : ∀ d : Fin 94,
    marked468 (vertex468 d) (vertex468 (table468.map.edge d)) ↔
      d ∈ table468.map.insertE darts468 := by decide +kernel

theorem source468 (et : List Color) :
    (cfmap selected468).map.CcRingTrace (cfcontract selected468)
      (cfring selected468).reverse et ↔
      ContractTrace graph468 marked468 boundary468.reverse et := by
  rw [contractTrace468]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces468 marked468 darts468
      marks468).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces468 marked468 darts468
      marks468 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def insertion018_073 : (subdivide graph018 5 4 15) ≃g graph073 where
  toEquiv := (finSuccEquiv' (5 : Fin 19)).symm
  map_rel_iff' := by decide +kernel

theorem triangle018_073 :
    (32 : Fin 80) ∈ ring018 ∧ table018.map.edge 32 = 33 ∧
      IsCyclicChain (fun x y => y = table018.map.node x) [33, 41, 34] ∧
      [33, 41, 34].map vertex018 = [4, 15, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks018_073 : ∀ x y : Option (Fin 18),
    lifted marked018 x y ↔ marked073 (insertion018_073 x) (insertion018_073 y) := by
  decide +kernel

def tail018_073 : List (Fin 18) := [3, 2, 1, 0, 10, 9, 8, 7, 6]

theorem lower018_073 : boundary018.reverse.rotate 6 =
    5 :: 4 :: tail018_073 := by decide +kernel

theorem upper018_073 :
    ((BoundaryTriangleRepair.ports (5 : Fin 18) 4 tail018_073).map
      insertion018_073).reverse.rotate 3 = boundary073.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend018_073
    (repair : RepairsContract graph073 marked073 boundary073.reverse) :
    RepairsContract graph018 marked018 boundary018.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower018_073]
  apply descent graph018 marked018 5 4 15 tail018_073
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion018_073
    (lifted marked018) marked073 marks018_073
    _ _ 3 upper018_073 repair


def insertion051_073 : (subdivide graph051 1 0 16) ≃g graph073 where
  toEquiv := (finSuccEquiv' (1 : Fin 19)).symm
  map_rel_iff' := by decide +kernel

theorem triangle051_073 :
    (46 : Fin 80) ∈ ring051 ∧ table051.map.edge 46 = 47 ∧
      IsCyclicChain (fun x y => y = table051.map.node x) [47, 57, 48] ∧
      [47, 57, 48].map vertex051 = [0, 16, 1] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks051_073 : ∀ x y : Option (Fin 18),
    lifted marked051 x y ↔ marked073 (insertion051_073 x) (insertion051_073 y) := by
  decide +kernel

def tail051_073 : List (Fin 18) := [10, 9, 8, 7, 6, 5, 4, 3, 2]

theorem lower051_073 : boundary051.reverse.rotate 10 =
    1 :: 0 :: tail051_073 := by decide +kernel

theorem upper051_073 :
    ((BoundaryTriangleRepair.ports (1 : Fin 18) 0 tail051_073).map
      insertion051_073).reverse.rotate 7 = boundary073.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend051_073
    (repair : RepairsContract graph073 marked073 boundary073.reverse) :
    RepairsContract graph051 marked051 boundary051.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower051_073]
  apply descent graph051 marked051 1 0 16 tail051_073
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion051_073
    (lifted marked051) marked073 marks051_073
    _ _ 7 upper051_073 repair


def insertion084_197 : (subdivide graph084 7 6 14) ≃g graph197 where
  toEquiv := (finSuccEquiv' (7 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle084_197 :
    (47 : Fin 90) ∈ ring084 ∧ table084.map.edge 47 = 46 ∧
      IsCyclicChain (fun x y => y = table084.map.node x) [46, 45, 48] ∧
      [46, 45, 48].map vertex084 = [6, 14, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks084_197 : ∀ x y : Option (Fin 20),
    lifted marked084 x y ↔ marked197 (insertion084_197 x) (insertion084_197 y) := by
  decide +kernel

def tail084_197 : List (Fin 20) := [5, 4, 3, 2, 1, 0, 11, 10, 9, 8]

theorem lower084_197 : boundary084.reverse.rotate 11 =
    7 :: 6 :: tail084_197 := by decide +kernel

theorem upper084_197 :
    ((BoundaryTriangleRepair.ports (7 : Fin 20) 6 tail084_197).map
      insertion084_197).reverse.rotate 8 = boundary197.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend084_197
    (repair : RepairsContract graph197 marked197 boundary197.reverse) :
    RepairsContract graph084 marked084 boundary084.reverse := by
  apply rotate_back _ _ _ 11
  rw [lower084_197]
  apply descent graph084 marked084 7 6 14 tail084_197
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion084_197
    (lifted marked084) marked197 marks084_197
    _ _ 8 upper084_197 repair


def insertion148_455 : (subdivide graph148 0 11 12) ≃g graph455 where
  toEquiv := (finSuccEquiv' (12 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle148_455 :
    (57 : Fin 90) ∈ ring148 ∧ table148.map.edge 57 = 56 ∧
      IsCyclicChain (fun x y => y = table148.map.node x) [56, 55, 70] ∧
      [56, 55, 70].map vertex148 = [11, 12, 0] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks148_455 : ∀ x y : Option (Fin 20),
    lifted marked148 x y ↔ marked455 (insertion148_455 x) (insertion148_455 y) := by
  decide +kernel

def tail148_455 : List (Fin 20) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1]

theorem lower148_455 : boundary148.reverse.rotate 11 =
    0 :: 11 :: tail148_455 := by decide +kernel

theorem upper148_455 :
    ((BoundaryTriangleRepair.ports (0 : Fin 20) 11 tail148_455).map
      insertion148_455).reverse.rotate 10 = boundary455.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend148_455
    (repair : RepairsContract graph455 marked455 boundary455.reverse) :
    RepairsContract graph148 marked148 boundary148.reverse := by
  apply rotate_back _ _ _ 11
  rw [lower148_455]
  apply descent graph148 marked148 0 11 12 tail148_455
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion148_455
    (lifted marked148) marked455 marks148_455
    _ _ 10 upper148_455 repair


def insertion191_219 : (subdivide graph191 0 1 19) ≃g graph219 where
  toEquiv := (finSuccEquiv' (1 : Fin 22)).symm
  map_rel_iff' := by decide +kernel

theorem triangle191_219 :
    (61 : Fin 94) ∈ ring191 ∧ table191.map.edge 61 = 60 ∧
      IsCyclicChain (fun x y => y = table191.map.node x) [60, 59, 62] ∧
      [60, 59, 62].map vertex191 = [1, 19, 0] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks191_219 : ∀ x y : Option (Fin 21),
    lifted marked191 x y ↔ marked219 (insertion191_219 x) (insertion191_219 y) := by
  decide +kernel

def tail191_219 : List (Fin 21) := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

theorem lower191_219 : boundary191.reverse.rotate 2 =
    0 :: 1 :: tail191_219 := by decide +kernel

theorem upper191_219 :
    ((BoundaryTriangleRepair.ports (0 : Fin 21) 1 tail191_219).map
      insertion191_219).reverse.rotate 13 = boundary219.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend191_219
    (repair : RepairsContract graph219 marked219 boundary219.reverse) :
    RepairsContract graph191 marked191 boundary191.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower191_219]
  apply descent graph191 marked191 0 1 19 tail191_219
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion191_219
    (lifted marked191) marked219 marks191_219
    _ _ 13 upper191_219 repair


def insertion335_410 : (subdivide graph335 5 4 15) ≃g graph410 where
  toEquiv := (finSuccEquiv' (5 : Fin 19)).symm
  map_rel_iff' := by decide +kernel

theorem triangle335_410 :
    (44 : Fin 80) ∈ ring335 ∧ table335.map.edge 44 = 45 ∧
      IsCyclicChain (fun x y => y = table335.map.node x) [45, 53, 46] ∧
      [45, 53, 46].map vertex335 = [4, 15, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks335_410 : ∀ x y : Option (Fin 18),
    lifted marked335 x y ↔ marked410 (insertion335_410 x) (insertion335_410 y) := by
  decide +kernel

def tail335_410 : List (Fin 18) := [3, 2, 1, 0, 10, 9, 8, 7, 6]

theorem lower335_410 : boundary335.reverse.rotate 6 =
    5 :: 4 :: tail335_410 := by decide +kernel

theorem upper335_410 :
    ((BoundaryTriangleRepair.ports (5 : Fin 18) 4 tail335_410).map
      insertion335_410).reverse.rotate 3 = boundary410.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend335_410
    (repair : RepairsContract graph410 marked410 boundary410.reverse) :
    RepairsContract graph335 marked335 boundary335.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower335_410]
  apply descent graph335 marked335 5 4 15 tail335_410
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion335_410
    (lifted marked335) marked410 marks335_410
    _ _ 3 upper335_410 repair


def insertion370_468 : (subdivide graph370 8 7 14) ≃g graph468 where
  toEquiv := (finSuccEquiv' (8 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle370_468 :
    (32 : Fin 90) ∈ ring370 ∧ table370.map.edge 32 = 33 ∧
      IsCyclicChain (fun x y => y = table370.map.node x) [33, 41, 34] ∧
      [33, 41, 34].map vertex370 = [7, 14, 8] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks370_468 : ∀ x y : Option (Fin 20),
    lifted marked370 x y ↔ marked468 (insertion370_468 x) (insertion370_468 y) := by
  decide +kernel

def tail370_468 : List (Fin 20) := [6, 5, 4, 3, 2, 1, 0, 11, 10, 9]

theorem lower370_468 : boundary370.reverse.rotate 4 =
    8 :: 7 :: tail370_468 := by decide +kernel

theorem upper370_468 :
    ((BoundaryTriangleRepair.ports (8 : Fin 20) 7 tail370_468).map
      insertion370_468).reverse.rotate 1 = boundary468.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend370_468
    (repair : RepairsContract graph468 marked468 boundary468.reverse) :
    RepairsContract graph370 marked370 boundary370.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower370_468]
  apply descent graph370 marked370 8 7 14 tail370_468
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion370_468
    (lifted marked370) marked468 marks370_468
    _ _ 1 upper370_468 repair


def insertion418_446 : (subdivide graph418 1 0 18) ≃g graph446 where
  toEquiv := (finSuccEquiv' (1 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle418_446 :
    (59 : Fin 90) ∈ ring418 ∧ table418.map.edge 59 = 58 ∧
      IsCyclicChain (fun x y => y = table418.map.node x) [58, 57, 60] ∧
      [58, 57, 60].map vertex418 = [0, 18, 1] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks418_446 : ∀ x y : Option (Fin 20),
    lifted marked418 x y ↔ marked446 (insertion418_446 x) (insertion418_446 y) := by
  decide +kernel

def tail418_446 : List (Fin 20) := [11, 10, 9, 8, 7, 6, 5, 4, 3, 2]

theorem lower418_446 : boundary418.reverse.rotate 10 =
    1 :: 0 :: tail418_446 := by decide +kernel

theorem upper418_446 :
    ((BoundaryTriangleRepair.ports (1 : Fin 20) 0 tail418_446).map
      insertion418_446).reverse.rotate 7 = boundary446.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend418_446
    (repair : RepairsContract graph446 marked446 boundary446.reverse) :
    RepairsContract graph418 marked418 boundary418.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower418_446]
  apply descent graph418 marked418 1 0 18 tail418_446
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion418_446
    (lifted marked418) marked446 marks418_446
    _ _ 7 upper418_446 repair


theorem base446 : CfReducible selected446 := by
  change CfReducible cf446
  exact Bulk.Hyb445.reducible 445 (by decide) (by decide)

theorem repair446 : RepairsContract graph446 marked446 boundary446.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base446.coclosure et ((source446 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace446 es).mp hs,ho⟩


theorem base468 : CfReducible selected468 := by
  change CfReducible cf468
  exact Bulk.Hyb467.reducible 467 (by decide) (by decide)

theorem repair468 : RepairsContract graph468 marked468 boundary468.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base468.coclosure et ((source468 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace468 es).mp hs,ho⟩


theorem repair018 : RepairsContract graph018 marked018 boundary018.reverse :=
  descend018_073 repair073

theorem reducible018 : CfReducible selected018 := by
  refine ⟨valid018,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair018 et ((source018 et).mp ht) outside closed start
  exact ⟨es,(ringTrace018 es).mpr hs,ho⟩


theorem repair051 : RepairsContract graph051 marked051 boundary051.reverse :=
  descend051_073 repair073

theorem reducible051 : CfReducible selected051 := by
  refine ⟨valid051,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair051 et ((source051 et).mp ht) outside closed start
  exact ⟨es,(ringTrace051 es).mpr hs,ho⟩


theorem repair084 : RepairsContract graph084 marked084 boundary084.reverse :=
  descend084_197 repair197

theorem reducible084 : CfReducible selected084 := by
  refine ⟨valid084,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair084 et ((source084 et).mp ht) outside closed start
  exact ⟨es,(ringTrace084 es).mpr hs,ho⟩


theorem repair148 : RepairsContract graph148 marked148 boundary148.reverse :=
  descend148_455 repair455

theorem reducible148 : CfReducible selected148 := by
  refine ⟨valid148,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair148 et ((source148 et).mp ht) outside closed start
  exact ⟨es,(ringTrace148 es).mpr hs,ho⟩


theorem repair191 : RepairsContract graph191 marked191 boundary191.reverse :=
  descend191_219 repair219

theorem reducible191 : CfReducible selected191 := by
  refine ⟨valid191,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair191 et ((source191 et).mp ht) outside closed start
  exact ⟨es,(ringTrace191 es).mpr hs,ho⟩


theorem repair335 : RepairsContract graph335 marked335 boundary335.reverse :=
  descend335_410 repair410

theorem reducible335 : CfReducible selected335 := by
  refine ⟨valid335,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair335 et ((source335 et).mp ht) outside closed start
  exact ⟨es,(ringTrace335 es).mpr hs,ho⟩


theorem repair370 : RepairsContract graph370 marked370 boundary370.reverse :=
  descend370_468 repair468

theorem reducible370 : CfReducible selected370 := by
  refine ⟨valid370,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair370 et ((source370 et).mp ht) outside closed start
  exact ⟨es,(ringTrace370 es).mpr hs,ho⟩


theorem repair418 : RepairsContract graph418 marked418 boundary418.reverse :=
  descend418_446 repair446

theorem reducible418 : CfReducible selected418 := by
  refine ⟨valid418,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair418 et ((source418 et).mp ht) outside closed start
  exact ⟨es,(ringTrace418 es).mpr hs,ho⟩


end FourColor.ReflectionSkeletonRepair
