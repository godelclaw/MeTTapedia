import MettapediaFourColor.SkeletonFifthInputs
import MettapediaFourColor.ConfigurationContractRepair
import FourColor.Bulk.Cfg.Hyb196
import FourColor.Bulk.Cfg.Grp13_04
import FourColor.Bulk.Cfg.Grp13_07

/-!
# Shared native contraction repairs inside one skeleton

Each lower member is obtained from a retained reference member by deleting
one actual boundary triangle. Selected edges include all contracted exterior
attachments, not only internal edges. One complete assignment, ordered ring
and common exterior are retained at every descent.

This applies the same graph-operation law; it does not assume numerical
degree monotonicity or classify arbitrary attachments by interior shape.
-/

namespace FourColor.SkeletonFifthRepair

open Color SkeletonFifthInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked086 (x y : Fin 20) : Prop :=
  (x=5 ∧ y=15) ∨
  (x=15 ∧ y=5) ∨
  (x=7 ∧ y=15) ∨
  (x=15 ∧ y=7) ∨
  (x=15 ∧ y=16) ∨
  (x=16 ∧ y=15)
instance (x y) : Decidable (marked086 x y) := by unfold marked086; infer_instance

theorem marks086 : ∀ d : Fin 90,
    marked086 (vertex086 d) (vertex086 (table086.map.edge d)) ↔
      d ∈ table086.map.insertE darts086 := by decide +kernel

theorem source086 (et : List Color) :
    (cfmap selected086).map.CcRingTrace (cfcontract selected086)
      (cfring selected086).reverse et ↔
      ContractTrace graph086 marked086 boundary086.reverse et := by
  rw [contractTrace086]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces086 marked086 darts086
      marks086).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces086 marked086 darts086
      marks086 k,hk⟩


def marked154 (x y : Fin 20) : Prop :=
  (x=5 ∧ y=15) ∨
  (x=15 ∧ y=5) ∨
  (x=7 ∧ y=15) ∨
  (x=15 ∧ y=7) ∨
  (x=15 ∧ y=16) ∨
  (x=16 ∧ y=15)
instance (x y) : Decidable (marked154 x y) := by unfold marked154; infer_instance

theorem marks154 : ∀ d : Fin 90,
    marked154 (vertex154 d) (vertex154 (table154.map.edge d)) ↔
      d ∈ table154.map.insertE darts154 := by decide +kernel

theorem source154 (et : List Color) :
    (cfmap selected154).map.CcRingTrace (cfcontract selected154)
      (cfring selected154).reverse et ↔
      ContractTrace graph154 marked154 boundary154.reverse et := by
  rw [contractTrace154]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces154 marked154 darts154
      marks154).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces154 marked154 darts154
      marks154 k,hk⟩


def marked157 (x y : Fin 20) : Prop := (x=12 ∧ y=13) ∨ (x=13 ∧ y=12)
instance (x y) : Decidable (marked157 x y) := by unfold marked157; infer_instance

theorem marks157 : ∀ d : Fin 90,
    marked157 (vertex157 d) (vertex157 (table157.map.edge d)) ↔
      d ∈ table157.map.insertE darts157 := by decide +kernel

theorem source157 (et : List Color) :
    (cfmap selected157).map.CcRingTrace (cfcontract selected157)
      (cfring selected157).reverse et ↔
      ContractTrace graph157 marked157 boundary157.reverse et := by
  rw [contractTrace157]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces157 marked157 darts157
      marks157).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces157 marked157 darts157
      marks157 k,hk⟩


def marked158 (x y : Fin 20) : Prop :=
  (x=5 ∧ y=15) ∨
  (x=15 ∧ y=5) ∨
  (x=7 ∧ y=15) ∨
  (x=15 ∧ y=7) ∨
  (x=15 ∧ y=16) ∨
  (x=16 ∧ y=15)
instance (x y) : Decidable (marked158 x y) := by unfold marked158; infer_instance

theorem marks158 : ∀ d : Fin 90,
    marked158 (vertex158 d) (vertex158 (table158.map.edge d)) ↔
      d ∈ table158.map.insertE darts158 := by decide +kernel

theorem source158 (et : List Color) :
    (cfmap selected158).map.CcRingTrace (cfcontract selected158)
      (cfring selected158).reverse et ↔
      ContractTrace graph158 marked158 boundary158.reverse et := by
  rw [contractTrace158]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces158 marked158 darts158
      marks158).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces158 marked158 darts158
      marks158 k,hk⟩


def marked197 (x y : Fin 21) : Prop := (x=13 ∧ y=14) ∨ (x=14 ∧ y=13)
instance (x y) : Decidable (marked197 x y) := by unfold marked197; infer_instance

theorem marks197 : ∀ d : Fin 94,
    marked197 (vertex197 d) (vertex197 (table197.map.edge d)) ↔
      d ∈ table197.map.insertE darts197 := by decide +kernel

theorem source197 (et : List Color) :
    (cfmap selected197).map.CcRingTrace (cfcontract selected197)
      (cfring selected197).reverse et ↔
      ContractTrace graph197 marked197 boundary197.reverse et := by
  rw [contractTrace197]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces197 marked197 darts197
      marks197).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces197 marked197 darts197
      marks197 k,hk⟩


def marked201 (x y : Fin 21) : Prop :=
  (x=6 ∧ y=16) ∨
  (x=16 ∧ y=6) ∨
  (x=8 ∧ y=16) ∨
  (x=16 ∧ y=8) ∨
  (x=16 ∧ y=17) ∨
  (x=17 ∧ y=16)
instance (x y) : Decidable (marked201 x y) := by unfold marked201; infer_instance

theorem marks201 : ∀ d : Fin 94,
    marked201 (vertex201 d) (vertex201 (table201.map.edge d)) ↔
      d ∈ table201.map.insertE darts201 := by decide +kernel

theorem source201 (et : List Color) :
    (cfmap selected201).map.CcRingTrace (cfcontract selected201)
      (cfring selected201).reverse et ↔
      ContractTrace graph201 marked201 boundary201.reverse et := by
  rw [contractTrace201]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces201 marked201 darts201
      marks201).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces201 marked201 darts201
      marks201 k,hk⟩


def marked247 (x y : Fin 20) : Prop :=
  (x=5 ∧ y=15) ∨
  (x=15 ∧ y=5) ∨
  (x=7 ∧ y=15) ∨
  (x=15 ∧ y=7) ∨
  (x=15 ∧ y=16) ∨
  (x=16 ∧ y=15)
instance (x y) : Decidable (marked247 x y) := by unfold marked247; infer_instance

theorem marks247 : ∀ d : Fin 90,
    marked247 (vertex247 d) (vertex247 (table247.map.edge d)) ↔
      d ∈ table247.map.insertE darts247 := by decide +kernel

theorem source247 (et : List Color) :
    (cfmap selected247).map.CcRingTrace (cfcontract selected247)
      (cfring selected247).reverse et ↔
      ContractTrace graph247 marked247 boundary247.reverse et := by
  rw [contractTrace247]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces247 marked247 darts247
      marks247).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces247 marked247 darts247
      marks247 k,hk⟩


def marked266 (x y : Fin 21) : Prop :=
  (x=6 ∧ y=16) ∨
  (x=16 ∧ y=6) ∨
  (x=8 ∧ y=16) ∨
  (x=16 ∧ y=8) ∨
  (x=16 ∧ y=17) ∨
  (x=17 ∧ y=16)
instance (x y) : Decidable (marked266 x y) := by unfold marked266; infer_instance

theorem marks266 : ∀ d : Fin 94,
    marked266 (vertex266 d) (vertex266 (table266.map.edge d)) ↔
      d ∈ table266.map.insertE darts266 := by decide +kernel

theorem source266 (et : List Color) :
    (cfmap selected266).map.CcRingTrace (cfcontract selected266)
      (cfring selected266).reverse et ↔
      ContractTrace graph266 marked266 boundary266.reverse et := by
  rw [contractTrace266]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces266 marked266 darts266
      marks266).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces266 marked266 darts266
      marks266 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def insertion086_201 : (subdivide graph086 1 0 16) ≃g graph201 where
  toEquiv := (finSuccEquiv' (1 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle086_201 :
    (32 : Fin 90) ∈ ring086 ∧ table086.map.edge 32 = 33 ∧
      IsCyclicChain (fun x y => y = table086.map.node x) [33, 43, 34] ∧
      [33, 43, 34].map vertex086 = [0, 16, 1] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks086_201 : ∀ x y : Option (Fin 20),
    lifted marked086 x y ↔ marked201 (insertion086_201 x) (insertion086_201 y) := by
  decide +kernel

def tail086_201 : List (Fin 20) := [11, 10, 9, 8, 7, 6, 5, 4, 3, 2]

theorem lower086_201 : boundary086.reverse.rotate 6 =
    1 :: 0 :: tail086_201 := by decide +kernel

theorem upper086_201 :
    ((BoundaryTriangleRepair.ports (1 : Fin 20) 0 tail086_201).map
      insertion086_201).rotate 7 = boundary201.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend086_201
    (repair : RepairsContract graph201 marked201 boundary201.reverse) :
    RepairsContract graph086 marked086 boundary086.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower086_201]
  apply descent graph086 marked086 1 0 16 tail086_201
    (by decide +kernel) (by decide +kernel)
  exact transport insertion086_201 (lifted marked086) marked201 marks086_201
    _ _ 7 upper086_201 repair


def insertion154_201 : (subdivide graph154 5 4 18) ≃g graph201 where
  toEquiv := (finSuccEquiv' (5 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle154_201 :
    (12 : Fin 90) ∈ ring154 ∧ table154.map.edge 12 = 13 ∧
      IsCyclicChain (fun x y => y = table154.map.node x) [13, 21, 14] ∧
      [13, 21, 14].map vertex154 = [4, 18, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks154_201 : ∀ x y : Option (Fin 20),
    lifted marked154 x y ↔ marked201 (insertion154_201 x) (insertion154_201 y) := by
  decide +kernel

def tail154_201 : List (Fin 20) := [3, 2, 1, 0, 11, 10, 9, 8, 7, 6]

theorem lower154_201 : boundary154.reverse.rotate 2 =
    5 :: 4 :: tail154_201 := by decide +kernel

theorem upper154_201 :
    ((BoundaryTriangleRepair.ports (5 : Fin 20) 4 tail154_201).map
      insertion154_201).rotate 11 = boundary201.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend154_201
    (repair : RepairsContract graph201 marked201 boundary201.reverse) :
    RepairsContract graph154 marked154 boundary154.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower154_201]
  apply descent graph154 marked154 5 4 18 tail154_201
    (by decide +kernel) (by decide +kernel)
  exact transport insertion154_201 (lifted marked154) marked201 marks154_201
    _ _ 11 upper154_201 repair


def insertion157_197 : (subdivide graph157 10 11 13) ≃g graph197 where
  toEquiv := (finSuccEquiv' (11 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle157_197 :
    (46 : Fin 90) ∈ ring157 ∧ table157.map.edge 46 = 47 ∧
      IsCyclicChain (fun x y => y = table157.map.node x) [47, 57, 48] ∧
      [47, 57, 48].map vertex157 = [11, 13, 10] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks157_197 : ∀ x y : Option (Fin 20),
    lifted marked157 x y ↔ marked197 (insertion157_197 x) (insertion157_197 y) := by
  decide +kernel

def tail157_197 : List (Fin 20) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

theorem lower157_197 : boundary157.reverse.rotate 6 =
    10 :: 11 :: tail157_197 := by decide +kernel

theorem upper157_197 :
    ((BoundaryTriangleRepair.ports (10 : Fin 20) 11 tail157_197).map
      insertion157_197).rotate 7 = boundary197.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend157_197
    (repair : RepairsContract graph197 marked197 boundary197.reverse) :
    RepairsContract graph157 marked157 boundary157.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower157_197]
  apply descent graph157 marked157 10 11 13 tail157_197
    (by decide +kernel) (by decide +kernel)
  exact transport insertion157_197 (lifted marked157) marked197 marks157_197
    _ _ 7 upper157_197 repair


def insertion158_266 : (subdivide graph158 0 1 16) ≃g graph266 where
  toEquiv := (finSuccEquiv' (1 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle158_266 :
    (51 : Fin 90) ∈ ring158 ∧ table158.map.edge 51 = 50 ∧
      IsCyclicChain (fun x y => y = table158.map.node x) [50, 49, 66] ∧
      [50, 49, 66].map vertex158 = [1, 16, 0] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks158_266 : ∀ x y : Option (Fin 20),
    lifted marked158 x y ↔ marked266 (insertion158_266 x) (insertion158_266 y) := by
  decide +kernel

def tail158_266 : List (Fin 20) := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

theorem lower158_266 : boundary158.reverse.rotate 7 =
    0 :: 1 :: tail158_266 := by decide +kernel

theorem upper158_266 :
    ((BoundaryTriangleRepair.ports (0 : Fin 20) 1 tail158_266).map
      insertion158_266).rotate 6 = boundary266.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend158_266
    (repair : RepairsContract graph266 marked266 boundary266.reverse) :
    RepairsContract graph158 marked158 boundary158.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower158_266]
  apply descent graph158 marked158 0 1 16 tail158_266
    (by decide +kernel) (by decide +kernel)
  exact transport insertion158_266 (lifted marked158) marked266 marks158_266
    _ _ 6 upper158_266 repair


def insertion247_266 : (subdivide graph247 4 5 18) ≃g graph266 where
  toEquiv := (finSuccEquiv' (5 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem triangle247_266 :
    (27 : Fin 90) ∈ ring247 ∧ table247.map.edge 27 = 26 ∧
      IsCyclicChain (fun x y => y = table247.map.node x) [26, 25, 28] ∧
      [26, 25, 28].map vertex247 = [5, 18, 4] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks247_266 : ∀ x y : Option (Fin 20),
    lifted marked247 x y ↔ marked266 (insertion247_266 x) (insertion247_266 y) := by
  decide +kernel

def tail247_266 : List (Fin 20) := [6, 7, 8, 9, 10, 11, 0, 1, 2, 3]

theorem lower247_266 : boundary247.reverse.rotate 11 =
    4 :: 5 :: tail247_266 := by decide +kernel

theorem upper247_266 :
    ((BoundaryTriangleRepair.ports (4 : Fin 20) 5 tail247_266).map
      insertion247_266).rotate 2 = boundary266.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend247_266
    (repair : RepairsContract graph266 marked266 boundary266.reverse) :
    RepairsContract graph247 marked247 boundary247.reverse := by
  apply rotate_back _ _ _ 11
  rw [lower247_266]
  apply descent graph247 marked247 4 5 18 tail247_266
    (by decide +kernel) (by decide +kernel)
  exact transport insertion247_266 (lifted marked247) marked266 marks247_266
    _ _ 2 upper247_266 repair


theorem base197 : CfReducible selected197 := by
  change CfReducible cf197
  exact Bulk.Hyb196.reducible 196 (by decide) (by decide)

theorem repair197 : RepairsContract graph197 marked197 boundary197.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base197.coclosure et ((source197 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace197 es).mp hs,ho⟩


theorem base201 : CfReducible selected201 := by
  change CfReducible cf201
  exact Bulk.Cfg200.reducible 200 (by decide) (by decide)

theorem repair201 : RepairsContract graph201 marked201 boundary201.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base201.coclosure et ((source201 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace201 es).mp hs,ho⟩


theorem base266 : CfReducible selected266 := by
  change CfReducible cf266
  exact Bulk.Cfg265.reducible 265 (by decide) (by decide)

theorem repair266 : RepairsContract graph266 marked266 boundary266.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base266.coclosure et ((source266 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace266 es).mp hs,ho⟩


theorem repair086 : RepairsContract graph086 marked086 boundary086.reverse :=
  descend086_201 repair201

theorem reducible086 : CfReducible selected086 := by
  refine ⟨valid086,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair086 et ((source086 et).mp ht) outside closed start
  exact ⟨es,(ringTrace086 es).mpr hs,ho⟩


theorem repair154 : RepairsContract graph154 marked154 boundary154.reverse :=
  descend154_201 repair201

theorem reducible154 : CfReducible selected154 := by
  refine ⟨valid154,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair154 et ((source154 et).mp ht) outside closed start
  exact ⟨es,(ringTrace154 es).mpr hs,ho⟩


theorem repair157 : RepairsContract graph157 marked157 boundary157.reverse :=
  descend157_197 repair197

theorem reducible157 : CfReducible selected157 := by
  refine ⟨valid157,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair157 et ((source157 et).mp ht) outside closed start
  exact ⟨es,(ringTrace157 es).mpr hs,ho⟩


theorem repair158 : RepairsContract graph158 marked158 boundary158.reverse :=
  descend158_266 repair266

theorem reducible158 : CfReducible selected158 := by
  refine ⟨valid158,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair158 et ((source158 et).mp ht) outside closed start
  exact ⟨es,(ringTrace158 es).mpr hs,ho⟩


theorem repair247 : RepairsContract graph247 marked247 boundary247.reverse :=
  descend247_266 repair266

theorem reducible247 : CfReducible selected247 := by
  refine ⟨valid247,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair247 et ((source247 et).mp ht) outside closed start
  exact ⟨es,(ringTrace247 es).mpr hs,ho⟩


end FourColor.SkeletonFifthRepair
