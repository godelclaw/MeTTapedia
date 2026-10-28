import MettapediaFourColor.SkeletonThirdInputs
import MettapediaFourColor.ConfigurationContractRepair
import FourColor.Bulk.Cfg.Hyb218
import FourColor.Bulk.Cfg.Grp12_08
import FourColor.Bulk.Cfg.Hyb584
import FourColor.Bulk.Cfg.Grp13_15
import FourColor.Bulk.Cfg.Hyb602

/-!
# Shared native contraction repairs inside one skeleton

Each lower member is obtained from a retained reference member by deleting
one actual boundary triangle. Selected edges include all contracted exterior
attachments, not only internal edges. One complete assignment, ordered ring
and common exterior are retained at every descent.

This applies the same graph-operation law; it does not assume numerical
degree monotonicity or classify arbitrary attachments by interior shape.
-/

namespace FourColor.SkeletonThirdRepair

open Color SkeletonThirdInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked103 (x y : Fin 21) : Prop := (x=13 ∧ y=19) ∨ (x=19 ∧ y=13)
instance (x y) : Decidable (marked103 x y) := by unfold marked103; infer_instance

theorem marks103 : ∀ d : Fin 94,
    marked103 (vertex103 d) (vertex103 (table103.map.edge d)) ↔
      d ∈ table103.map.insertE darts103 := by decide +kernel

theorem source103 (et : List Color) :
    (cfmap selected103).map.CcRingTrace (cfcontract selected103)
      (cfring selected103).reverse et ↔
      ContractTrace graph103 marked103 boundary103.reverse et := by
  rw [contractTrace103]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces103 marked103 darts103
      marks103).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces103 marked103 darts103
      marks103 k,hk⟩


def marked182 (x y : Fin 21) : Prop := (x=13 ∧ y=19) ∨ (x=19 ∧ y=13)
instance (x y) : Decidable (marked182 x y) := by unfold marked182; infer_instance

theorem marks182 : ∀ d : Fin 94,
    marked182 (vertex182 d) (vertex182 (table182.map.edge d)) ↔
      d ∈ table182.map.insertE darts182 := by decide +kernel

theorem source182 (et : List Color) :
    (cfmap selected182).map.CcRingTrace (cfcontract selected182)
      (cfring selected182).reverse et ↔
      ContractTrace graph182 marked182 boundary182.reverse et := by
  rw [contractTrace182]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces182 marked182 darts182
      marks182).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces182 marked182 darts182
      marks182 k,hk⟩


def marked192 (x y : Fin 21) : Prop := (x=13 ∧ y=19) ∨ (x=19 ∧ y=13)
instance (x y) : Decidable (marked192 x y) := by unfold marked192; infer_instance

theorem marks192 : ∀ d : Fin 94,
    marked192 (vertex192 d) (vertex192 (table192.map.edge d)) ↔
      d ∈ table192.map.insertE darts192 := by decide +kernel

theorem source192 (et : List Color) :
    (cfmap selected192).map.CcRingTrace (cfcontract selected192)
      (cfring selected192).reverse et ↔
      ContractTrace graph192 marked192 boundary192.reverse et := by
  rw [contractTrace192]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces192 marked192 darts192
      marks192).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces192 marked192 darts192
      marks192 k,hk⟩


def marked219 (x y : Fin 22) : Prop := (x=14 ∧ y=20) ∨ (x=20 ∧ y=14)
instance (x y) : Decidable (marked219 x y) := by unfold marked219; infer_instance

theorem marks219 : ∀ d : Fin 98,
    marked219 (vertex219 d) (vertex219 (table219.map.edge d)) ↔
      d ∈ table219.map.insertE darts219 := by decide +kernel

theorem source219 (et : List Color) :
    (cfmap selected219).map.CcRingTrace (cfcontract selected219)
      (cfring selected219).reverse et ↔
      ContractTrace graph219 marked219 boundary219.reverse et := by
  rw [contractTrace219]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces219 marked219 darts219
      marks219).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces219 marked219 darts219
      marks219 k,hk⟩


def marked366 (x y : Fin 20) : Prop := (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked366 x y) := by unfold marked366; infer_instance

theorem marks366 : ∀ d : Fin 90,
    marked366 (vertex366 d) (vertex366 (table366.map.edge d)) ↔
      d ∈ table366.map.insertE darts366 := by decide +kernel

theorem source366 (et : List Color) :
    (cfmap selected366).map.CcRingTrace (cfcontract selected366)
      (cfring selected366).reverse et ↔
      ContractTrace graph366 marked366 boundary366.reverse et := by
  rw [contractTrace366]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces366 marked366 darts366
      marks366).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces366 marked366 darts366
      marks366 k,hk⟩


def marked431 (x y : Fin 20) : Prop := (x=12 ∧ y=16) ∨ (x=16 ∧ y=12)
instance (x y) : Decidable (marked431 x y) := by unfold marked431; infer_instance

theorem marks431 : ∀ d : Fin 90,
    marked431 (vertex431 d) (vertex431 (table431.map.edge d)) ↔
      d ∈ table431.map.insertE darts431 := by decide +kernel

theorem source431 (et : List Color) :
    (cfmap selected431).map.CcRingTrace (cfcontract selected431)
      (cfring selected431).reverse et ↔
      ContractTrace graph431 marked431 boundary431.reverse et := by
  rw [contractTrace431]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces431 marked431 darts431
      marks431).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces431 marked431 darts431
      marks431 k,hk⟩


def marked572 (x y : Fin 19) : Prop := (x=11 ∧ y=17) ∨ (x=17 ∧ y=11)
instance (x y) : Decidable (marked572 x y) := by unfold marked572; infer_instance

theorem marks572 : ∀ d : Fin 86,
    marked572 (vertex572 d) (vertex572 (table572.map.edge d)) ↔
      d ∈ table572.map.insertE darts572 := by decide +kernel

theorem source572 (et : List Color) :
    (cfmap selected572).map.CcRingTrace (cfcontract selected572)
      (cfring selected572).reverse et ↔
      ContractTrace graph572 marked572 boundary572.reverse et := by
  rw [contractTrace572]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces572 marked572 darts572
      marks572).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces572 marked572 darts572
      marks572 k,hk⟩


def marked577 (x y : Fin 20) : Prop := (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked577 x y) := by unfold marked577; infer_instance

theorem marks577 : ∀ d : Fin 90,
    marked577 (vertex577 d) (vertex577 (table577.map.edge d)) ↔
      d ∈ table577.map.insertE darts577 := by decide +kernel

theorem source577 (et : List Color) :
    (cfmap selected577).map.CcRingTrace (cfcontract selected577)
      (cfring selected577).reverse et ↔
      ContractTrace graph577 marked577 boundary577.reverse et := by
  rw [contractTrace577]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces577 marked577 darts577
      marks577).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces577 marked577 darts577
      marks577 k,hk⟩


def marked578 (x y : Fin 20) : Prop := (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked578 x y) := by unfold marked578; infer_instance

theorem marks578 : ∀ d : Fin 90,
    marked578 (vertex578 d) (vertex578 (table578.map.edge d)) ↔
      d ∈ table578.map.insertE darts578 := by decide +kernel

theorem source578 (et : List Color) :
    (cfmap selected578).map.CcRingTrace (cfcontract selected578)
      (cfring selected578).reverse et ↔
      ContractTrace graph578 marked578 boundary578.reverse et := by
  rw [contractTrace578]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces578 marked578 darts578
      marks578).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces578 marked578 darts578
      marks578 k,hk⟩


def marked580 (x y : Fin 20) : Prop := (x=12 ∧ y=18) ∨ (x=18 ∧ y=12)
instance (x y) : Decidable (marked580 x y) := by unfold marked580; infer_instance

theorem marks580 : ∀ d : Fin 90,
    marked580 (vertex580 d) (vertex580 (table580.map.edge d)) ↔
      d ∈ table580.map.insertE darts580 := by decide +kernel

theorem source580 (et : List Color) :
    (cfmap selected580).map.CcRingTrace (cfcontract selected580)
      (cfring selected580).reverse et ↔
      ContractTrace graph580 marked580 boundary580.reverse et := by
  rw [contractTrace580]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces580 marked580 darts580
      marks580).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces580 marked580 darts580
      marks580 k,hk⟩


def marked582 (x y : Fin 20) : Prop := (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked582 x y) := by unfold marked582; infer_instance

theorem marks582 : ∀ d : Fin 90,
    marked582 (vertex582 d) (vertex582 (table582.map.edge d)) ↔
      d ∈ table582.map.insertE darts582 := by decide +kernel

theorem source582 (et : List Color) :
    (cfmap selected582).map.CcRingTrace (cfcontract selected582)
      (cfring selected582).reverse et ↔
      ContractTrace graph582 marked582 boundary582.reverse et := by
  rw [contractTrace582]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces582 marked582 darts582
      marks582).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces582 marked582 darts582
      marks582 k,hk⟩


def marked585 (x y : Fin 21) : Prop := (x=13 ∧ y=16) ∨ (x=16 ∧ y=13)
instance (x y) : Decidable (marked585 x y) := by unfold marked585; infer_instance

theorem marks585 : ∀ d : Fin 94,
    marked585 (vertex585 d) (vertex585 (table585.map.edge d)) ↔
      d ∈ table585.map.insertE darts585 := by decide +kernel

theorem source585 (et : List Color) :
    (cfmap selected585).map.CcRingTrace (cfcontract selected585)
      (cfring selected585).reverse et ↔
      ContractTrace graph585 marked585 boundary585.reverse et := by
  rw [contractTrace585]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces585 marked585 darts585
      marks585).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces585 marked585 darts585
      marks585 k,hk⟩


def marked587 (x y : Fin 21) : Prop := (x=13 ∧ y=16) ∨ (x=16 ∧ y=13)
instance (x y) : Decidable (marked587 x y) := by unfold marked587; infer_instance

theorem marks587 : ∀ d : Fin 94,
    marked587 (vertex587 d) (vertex587 (table587.map.edge d)) ↔
      d ∈ table587.map.insertE darts587 := by decide +kernel

theorem source587 (et : List Color) :
    (cfmap selected587).map.CcRingTrace (cfcontract selected587)
      (cfring selected587).reverse et ↔
      ContractTrace graph587 marked587 boundary587.reverse et := by
  rw [contractTrace587]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces587 marked587 darts587
      marks587).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces587 marked587 darts587
      marks587 k,hk⟩


def marked598 (x y : Fin 20) : Prop := (x=12 ∧ y=16) ∨ (x=16 ∧ y=12)
instance (x y) : Decidable (marked598 x y) := by unfold marked598; infer_instance

theorem marks598 : ∀ d : Fin 90,
    marked598 (vertex598 d) (vertex598 (table598.map.edge d)) ↔
      d ∈ table598.map.insertE darts598 := by decide +kernel

theorem source598 (et : List Color) :
    (cfmap selected598).map.CcRingTrace (cfcontract selected598)
      (cfring selected598).reverse et ↔
      ContractTrace graph598 marked598 boundary598.reverse et := by
  rw [contractTrace598]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces598 marked598 darts598
      marks598).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces598 marked598 darts598
      marks598 k,hk⟩


def marked603 (x y : Fin 21) : Prop := (x=13 ∧ y=17) ∨ (x=17 ∧ y=13)
instance (x y) : Decidable (marked603 x y) := by unfold marked603; infer_instance

theorem marks603 : ∀ d : Fin 94,
    marked603 (vertex603 d) (vertex603 (table603.map.edge d)) ↔
      d ∈ table603.map.insertE darts603 := by decide +kernel

theorem source603 (et : List Color) :
    (cfmap selected603).map.CcRingTrace (cfcontract selected603)
      (cfring selected603).reverse et ↔
      ContractTrace graph603 marked603 boundary603.reverse et := by
  rw [contractTrace603]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces603 marked603 darts603
      marks603).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces603 marked603 darts603
      marks603 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def insertion103_219 : (subdivide graph103 5 4 18) ≃g graph219 where
  toEquiv := (finSuccEquiv' (5 : Fin 22)).symm
  map_rel_iff' := by decide +kernel

theorem triangle103_219 :
    (42 : Fin 94) ∈ ring103 ∧ table103.map.edge 42 = 43 ∧
      IsCyclicChain (fun x y => y = table103.map.node x) [43, 51, 44] ∧
      [43, 51, 44].map vertex103 = [4, 18, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks103_219 : ∀ x y : Option (Fin 21),
    lifted marked103 x y ↔ marked219 (insertion103_219 x) (insertion103_219 y) := by
  decide +kernel

def tail103_219 : List (Fin 21) := [3, 2, 1, 0, 12, 11, 10, 9, 8, 7, 6]

theorem lower103_219 : boundary103.reverse.rotate 8 =
    5 :: 4 :: tail103_219 := by decide +kernel

theorem upper103_219 :
    ((BoundaryTriangleRepair.ports (5 : Fin 21) 4 tail103_219).map
      insertion103_219).rotate 6 = boundary219.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend103_219
    (repair : RepairsContract graph219 marked219 boundary219.reverse) :
    RepairsContract graph103 marked103 boundary103.reverse := by
  apply rotate_back _ _ _ 8
  rw [lower103_219]
  apply descent graph103 marked103 5 4 18 tail103_219
    (by decide +kernel) (by decide +kernel)
  exact transport insertion103_219 (lifted marked103) marked219 marks103_219
    _ _ 6 upper103_219 repair


def insertion182_219 : (subdivide graph182 11 10 15) ≃g graph219 where
  toEquiv := (finSuccEquiv' (11 : Fin 22)).symm
  map_rel_iff' := by decide +kernel

theorem triangle182_219 :
    (12 : Fin 94) ∈ ring182 ∧ table182.map.edge 12 = 13 ∧
      IsCyclicChain (fun x y => y = table182.map.node x) [13, 21, 14] ∧
      [13, 21, 14].map vertex182 = [10, 15, 11] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks182_219 : ∀ x y : Option (Fin 21),
    lifted marked182 x y ↔ marked219 (insertion182_219 x) (insertion182_219 y) := by
  decide +kernel

def tail182_219 : List (Fin 21) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12]

theorem lower182_219 : boundary182.reverse.rotate 2 =
    11 :: 10 :: tail182_219 := by decide +kernel

theorem upper182_219 :
    ((BoundaryTriangleRepair.ports (11 : Fin 21) 10 tail182_219).map
      insertion182_219).rotate 12 = boundary219.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend182_219
    (repair : RepairsContract graph219 marked219 boundary219.reverse) :
    RepairsContract graph182 marked182 boundary182.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower182_219]
  apply descent graph182 marked182 11 10 15 tail182_219
    (by decide +kernel) (by decide +kernel)
  exact transport insertion182_219 (lifted marked182) marked219 marks182_219
    _ _ 12 upper182_219 repair


def insertion192_219 : (subdivide graph192 9 8 16) ≃g graph219 where
  toEquiv := (finSuccEquiv' (9 : Fin 22)).symm
  map_rel_iff' := by decide +kernel

theorem triangle192_219 :
    (22 : Fin 94) ∈ ring192 ∧ table192.map.edge 22 = 23 ∧
      IsCyclicChain (fun x y => y = table192.map.node x) [23, 31, 24] ∧
      [23, 31, 24].map vertex192 = [8, 16, 9] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks192_219 : ∀ x y : Option (Fin 21),
    lifted marked192 x y ↔ marked219 (insertion192_219 x) (insertion192_219 y) := by
  decide +kernel

def tail192_219 : List (Fin 21) := [7, 6, 5, 4, 3, 2, 1, 0, 12, 11, 10]

theorem lower192_219 : boundary192.reverse.rotate 4 =
    9 :: 8 :: tail192_219 := by decide +kernel

theorem upper192_219 :
    ((BoundaryTriangleRepair.ports (9 : Fin 21) 8 tail192_219).map
      insertion192_219).rotate 10 = boundary219.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend192_219
    (repair : RepairsContract graph219 marked219 boundary219.reverse) :
    RepairsContract graph192 marked192 boundary192.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower192_219]
  apply descent graph192 marked192 9 8 16 tail192_219
    (by decide +kernel) (by decide +kernel)
  exact transport insertion192_219 (lifted marked192) marked219 marks192_219
    _ _ 10 upper192_219 repair


def insertion366_585 : (subdivide graph366 0 11 12) ≃g graph585 where
  toEquiv := (finSuccEquiv' (12 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle366_585 :
    (12 : Fin 90) ∈ ring366 ∧ table366.map.edge 12 = 13 ∧
      IsCyclicChain (fun x y => y = table366.map.node x) [13, 21, 14] ∧
      [13, 21, 14].map vertex366 = [11, 12, 0] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks366_585 : ∀ x y : Option (Fin 20),
    lifted marked366 x y ↔ marked585 (insertion366_585 x) (insertion366_585 y) := by
  decide +kernel

def tail366_585 : List (Fin 20) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1]

theorem lower366_585 : boundary366.reverse.rotate 11 =
    0 :: 11 :: tail366_585 := by decide +kernel

theorem upper366_585 :
    ((BoundaryTriangleRepair.ports (0 : Fin 20) 11 tail366_585).map
      insertion366_585).rotate 0 = boundary585.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend366_585
    (repair : RepairsContract graph585 marked585 boundary585.reverse) :
    RepairsContract graph366 marked366 boundary366.reverse := by
  apply rotate_back _ _ _ 11
  rw [lower366_585]
  apply descent graph366 marked366 0 11 12 tail366_585
    (by decide +kernel) (by decide +kernel)
  exact transport insertion366_585 (lifted marked366) marked585 marks366_585
    _ _ 0 upper366_585 repair


def insertion431_603 : (subdivide graph431 11 0 12) ≃g graph603 where
  toEquiv := (finSuccEquiv' (12 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle431_603 :
    (48 : Fin 90) ∈ ring431 ∧ table431.map.edge 48 = 49 ∧
      IsCyclicChain (fun x y => y = table431.map.node x) [49, 59, 50] ∧
      [49, 59, 50].map vertex431 = [0, 12, 11] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks431_603 : ∀ x y : Option (Fin 20),
    lifted marked431 x y ↔ marked603 (insertion431_603 x) (insertion431_603 y) := by
  decide +kernel

def tail431_603 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

theorem lower431_603 : boundary431.reverse.rotate 2 =
    11 :: 0 :: tail431_603 := by decide +kernel

theorem upper431_603 :
    ((BoundaryTriangleRepair.ports (11 : Fin 20) 0 tail431_603).map
      insertion431_603).rotate 0 = boundary603.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend431_603
    (repair : RepairsContract graph603 marked603 boundary603.reverse) :
    RepairsContract graph431 marked431 boundary431.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower431_603]
  apply descent graph431 marked431 11 0 12 tail431_603
    (by decide +kernel) (by decide +kernel)
  exact transport insertion431_603 (lifted marked431) marked603 marks431_603
    _ _ 0 upper431_603 repair


def insertion572_580 : (subdivide graph572 6 5 14) ≃g graph580 where
  toEquiv := (finSuccEquiv' (6 : Fin 20)).symm
  map_rel_iff' := by decide +kernel

theorem triangle572_580 :
    (46 : Fin 86) ∈ ring572 ∧ table572.map.edge 46 = 47 ∧
      IsCyclicChain (fun x y => y = table572.map.node x) [47, 61, 48] ∧
      [47, 61, 48].map vertex572 = [5, 14, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks572_580 : ∀ x y : Option (Fin 19),
    lifted marked572 x y ↔ marked580 (insertion572_580 x) (insertion572_580 y) := by
  decide +kernel

def tail572_580 : List (Fin 19) := [4, 3, 2, 1, 0, 10, 9, 8, 7]

theorem lower572_580 : boundary572.reverse.rotate 5 =
    6 :: 5 :: tail572_580 := by decide +kernel

theorem upper572_580 :
    ((BoundaryTriangleRepair.ports (6 : Fin 19) 5 tail572_580).map
      insertion572_580).rotate 7 = boundary580.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend572_580
    (repair : RepairsContract graph580 marked580 boundary580.reverse) :
    RepairsContract graph572 marked572 boundary572.reverse := by
  apply rotate_back _ _ _ 5
  rw [lower572_580]
  apply descent graph572 marked572 6 5 14 tail572_580
    (by decide +kernel) (by decide +kernel)
  exact transport insertion572_580 (lifted marked572) marked580 marks572_580
    _ _ 7 upper572_580 repair


def insertion577_585 : (subdivide graph577 8 7 14) ≃g graph585 where
  toEquiv := (finSuccEquiv' (8 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle577_585 :
    (32 : Fin 90) ∈ ring577 ∧ table577.map.edge 32 = 33 ∧
      IsCyclicChain (fun x y => y = table577.map.node x) [33, 43, 34] ∧
      [33, 43, 34].map vertex577 = [7, 14, 8] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks577_585 : ∀ x y : Option (Fin 20),
    lifted marked577 x y ↔ marked585 (insertion577_585 x) (insertion577_585 y) := by
  decide +kernel

def tail577_585 : List (Fin 20) := [6, 5, 4, 3, 2, 1, 0, 11, 10, 9]

theorem lower577_585 : boundary577.reverse.rotate 4 =
    8 :: 7 :: tail577_585 := by decide +kernel

theorem upper577_585 :
    ((BoundaryTriangleRepair.ports (8 : Fin 20) 7 tail577_585).map
      insertion577_585).rotate 9 = boundary585.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend577_585
    (repair : RepairsContract graph585 marked585 boundary585.reverse) :
    RepairsContract graph577 marked577 boundary577.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower577_585]
  apply descent graph577 marked577 8 7 14 tail577_585
    (by decide +kernel) (by decide +kernel)
  exact transport insertion577_585 (lifted marked577) marked585 marks577_585
    _ _ 9 upper577_585 repair


def insertion578_587 : (subdivide graph578 8 7 14) ≃g graph587 where
  toEquiv := (finSuccEquiv' (8 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle578_587 :
    (32 : Fin 90) ∈ ring578 ∧ table578.map.edge 32 = 33 ∧
      IsCyclicChain (fun x y => y = table578.map.node x) [33, 43, 34] ∧
      [33, 43, 34].map vertex578 = [7, 14, 8] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks578_587 : ∀ x y : Option (Fin 20),
    lifted marked578 x y ↔ marked587 (insertion578_587 x) (insertion578_587 y) := by
  decide +kernel

def tail578_587 : List (Fin 20) := [6, 5, 4, 3, 2, 1, 0, 11, 10, 9]

theorem lower578_587 : boundary578.reverse.rotate 4 =
    8 :: 7 :: tail578_587 := by decide +kernel

theorem upper578_587 :
    ((BoundaryTriangleRepair.ports (8 : Fin 20) 7 tail578_587).map
      insertion578_587).rotate 9 = boundary587.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend578_587
    (repair : RepairsContract graph587 marked587 boundary587.reverse) :
    RepairsContract graph578 marked578 boundary578.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower578_587]
  apply descent graph578 marked578 8 7 14 tail578_587
    (by decide +kernel) (by decide +kernel)
  exact transport insertion578_587 (lifted marked578) marked587 marks578_587
    _ _ 9 upper578_587 repair


def insertion582_587 : (subdivide graph582 5 4 16) ≃g graph587 where
  toEquiv := (finSuccEquiv' (5 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle582_587 :
    (60 : Fin 90) ∈ ring582 ∧ table582.map.edge 60 = 61 ∧
      IsCyclicChain (fun x y => y = table582.map.node x) [61, 75, 62] ∧
      [61, 75, 62].map vertex582 = [4, 16, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks582_587 : ∀ x y : Option (Fin 20),
    lifted marked582 x y ↔ marked587 (insertion582_587 x) (insertion582_587 y) := by
  decide +kernel

def tail582_587 : List (Fin 20) := [3, 2, 1, 0, 11, 10, 9, 8, 7, 6]

theorem lower582_587 : boundary582.reverse.rotate 7 =
    5 :: 4 :: tail582_587 := by decide +kernel

theorem upper582_587 :
    ((BoundaryTriangleRepair.ports (5 : Fin 20) 4 tail582_587).map
      insertion582_587).rotate 6 = boundary587.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend582_587
    (repair : RepairsContract graph587 marked587 boundary587.reverse) :
    RepairsContract graph582 marked582 boundary582.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower582_587]
  apply descent graph582 marked582 5 4 16 tail582_587
    (by decide +kernel) (by decide +kernel)
  exact transport insertion582_587 (lifted marked582) marked587 marks582_587
    _ _ 6 upper582_587 repair


def insertion598_603 : (subdivide graph598 7 8 14) ≃g graph603 where
  toEquiv := (finSuccEquiv' (8 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle598_603 :
    (27 : Fin 90) ∈ ring598 ∧ table598.map.edge 27 = 26 ∧
      IsCyclicChain (fun x y => y = table598.map.node x) [26, 25, 28] ∧
      [26, 25, 28].map vertex598 = [8, 14, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks598_603 : ∀ x y : Option (Fin 20),
    lifted marked598 x y ↔ marked603 (insertion598_603 x) (insertion598_603 y) := by
  decide +kernel

def tail598_603 : List (Fin 20) := [9, 10, 11, 0, 1, 2, 3, 4, 5, 6]

theorem lower598_603 : boundary598.reverse.rotate 9 =
    7 :: 8 :: tail598_603 := by decide +kernel

theorem upper598_603 :
    ((BoundaryTriangleRepair.ports (7 : Fin 20) 8 tail598_603).map
      insertion598_603).rotate 4 = boundary603.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend598_603
    (repair : RepairsContract graph603 marked603 boundary603.reverse) :
    RepairsContract graph598 marked598 boundary598.reverse := by
  apply rotate_back _ _ _ 9
  rw [lower598_603]
  apply descent graph598 marked598 7 8 14 tail598_603
    (by decide +kernel) (by decide +kernel)
  exact transport insertion598_603 (lifted marked598) marked603 marks598_603
    _ _ 4 upper598_603 repair


theorem base219 : CfReducible selected219 := by
  change CfReducible cf219
  exact Bulk.Hyb218.reducible 218 (by decide) (by decide)

theorem repair219 : RepairsContract graph219 marked219 boundary219.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base219.coclosure et ((source219 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace219 es).mp hs,ho⟩


theorem base580 : CfReducible selected580 := by
  change CfReducible cf580
  exact Bulk.Cfg579.reducible 579 (by decide) (by decide)

theorem repair580 : RepairsContract graph580 marked580 boundary580.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base580.coclosure et ((source580 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace580 es).mp hs,ho⟩


theorem base585 : CfReducible selected585 := by
  change CfReducible cf585
  exact Bulk.Hyb584.reducible 584 (by decide) (by decide)

theorem repair585 : RepairsContract graph585 marked585 boundary585.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base585.coclosure et ((source585 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace585 es).mp hs,ho⟩


theorem base587 : CfReducible selected587 := by
  change CfReducible cf587
  exact Bulk.Cfg586.reducible 586 (by decide) (by decide)

theorem repair587 : RepairsContract graph587 marked587 boundary587.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base587.coclosure et ((source587 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace587 es).mp hs,ho⟩


theorem base603 : CfReducible selected603 := by
  change CfReducible cf603
  exact Bulk.Hyb602.reducible 602 (by decide) (by decide)

theorem repair603 : RepairsContract graph603 marked603 boundary603.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base603.coclosure et ((source603 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace603 es).mp hs,ho⟩


theorem repair103 : RepairsContract graph103 marked103 boundary103.reverse :=
  descend103_219 repair219

theorem reducible103 : CfReducible selected103 := by
  refine ⟨valid103,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair103 et ((source103 et).mp ht) outside closed start
  exact ⟨es,(ringTrace103 es).mpr hs,ho⟩


theorem repair182 : RepairsContract graph182 marked182 boundary182.reverse :=
  descend182_219 repair219

theorem reducible182 : CfReducible selected182 := by
  refine ⟨valid182,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair182 et ((source182 et).mp ht) outside closed start
  exact ⟨es,(ringTrace182 es).mpr hs,ho⟩


theorem repair192 : RepairsContract graph192 marked192 boundary192.reverse :=
  descend192_219 repair219

theorem reducible192 : CfReducible selected192 := by
  refine ⟨valid192,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair192 et ((source192 et).mp ht) outside closed start
  exact ⟨es,(ringTrace192 es).mpr hs,ho⟩


theorem repair366 : RepairsContract graph366 marked366 boundary366.reverse :=
  descend366_585 repair585

theorem reducible366 : CfReducible selected366 := by
  refine ⟨valid366,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair366 et ((source366 et).mp ht) outside closed start
  exact ⟨es,(ringTrace366 es).mpr hs,ho⟩


theorem repair431 : RepairsContract graph431 marked431 boundary431.reverse :=
  descend431_603 repair603

theorem reducible431 : CfReducible selected431 := by
  refine ⟨valid431,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair431 et ((source431 et).mp ht) outside closed start
  exact ⟨es,(ringTrace431 es).mpr hs,ho⟩


theorem repair572 : RepairsContract graph572 marked572 boundary572.reverse :=
  descend572_580 repair580

theorem reducible572 : CfReducible selected572 := by
  refine ⟨valid572,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair572 et ((source572 et).mp ht) outside closed start
  exact ⟨es,(ringTrace572 es).mpr hs,ho⟩


theorem repair577 : RepairsContract graph577 marked577 boundary577.reverse :=
  descend577_585 repair585

theorem reducible577 : CfReducible selected577 := by
  refine ⟨valid577,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair577 et ((source577 et).mp ht) outside closed start
  exact ⟨es,(ringTrace577 es).mpr hs,ho⟩


theorem repair578 : RepairsContract graph578 marked578 boundary578.reverse :=
  descend578_587 repair587

theorem reducible578 : CfReducible selected578 := by
  refine ⟨valid578,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair578 et ((source578 et).mp ht) outside closed start
  exact ⟨es,(ringTrace578 es).mpr hs,ho⟩


theorem repair582 : RepairsContract graph582 marked582 boundary582.reverse :=
  descend582_587 repair587

theorem reducible582 : CfReducible selected582 := by
  refine ⟨valid582,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair582 et ((source582 et).mp ht) outside closed start
  exact ⟨es,(ringTrace582 es).mpr hs,ho⟩


theorem repair598 : RepairsContract graph598 marked598 boundary598.reverse :=
  descend598_603 repair603

theorem reducible598 : CfReducible selected598 := by
  refine ⟨valid598,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair598 et ((source598 et).mp ht) outside closed start
  exact ⟨es,(ringTrace598 es).mpr hs,ho⟩


end FourColor.SkeletonThirdRepair
