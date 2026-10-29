import MettapediaFourColor.FanDegreeContractInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Grp09_00
import FourColor.Bulk.Cfg.Grp10_00
import FourColor.Bulk.Cfg.Grp11_02
import FourColor.Bulk.Cfg.Grp12_09

/-!
# One boundary-triangle operation shares four bounded fan repairs

The pure-five fans at hub degrees seven through ten inherit contraction
repairs from their one-six extensions. Every native graph, ordered ring
and selected edge is transported exactly. One complete contracted
assignment and one common exterior are retained through the operation.

The four upper repairs remain independent reference certificates. This
does not prove arbitrary degree monotonicity or the independent
certificate-free higher-fan source strategy. The degree-seven pure-five
member already has its separate uniform native reduction.
-/

namespace FourColor.FanDegreeContractRepair

open Color FanDegreeContractInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked024 (x y : Fin 13) : Prop := (x=8 ∧ y=10) ∨ (x=10 ∧ y=8)
instance (x y) : Decidable (marked024 x y) := by unfold marked024; infer_instance

theorem marks024 : ∀ d : Fin 56,
    marked024 (vertex024 d) (vertex024 (table024.map.edge d)) ↔
      d ∈ table024.map.insertE darts024 := by decide +kernel

theorem source024 (et : List Color) :
    (cfmap selected024).map.CcRingTrace (cfcontract selected024)
      (cfring selected024).reverse et ↔
      ContractTrace graph024 marked024 boundary024.reverse et := by
  rw [contractTrace024]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces024 marked024 darts024
      marks024).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces024 marked024 darts024
      marks024 k,hk⟩

theorem prescribed024 :
    (List.finRange 5).map (fun i =>
      (Finset.univ.filter (fun v : Fin 13 =>
        graph024.Adj ⟨8 + i.val,by omega⟩ v)).card) = [7, 5, 5, 5, 5] := by
  decide +kernel

theorem interior024 : ∀ i : Fin 5,
    (⟨8 + i.val,by omega⟩ : Fin 13) ∉ boundary024 := by decide +kernel


def marked026 (x y : Fin 14) : Prop := (x=9 ∧ y=11) ∨ (x=11 ∧ y=9)
instance (x y) : Decidable (marked026 x y) := by unfold marked026; infer_instance

theorem marks026 : ∀ d : Fin 60,
    marked026 (vertex026 d) (vertex026 (table026.map.edge d)) ↔
      d ∈ table026.map.insertE darts026 := by decide +kernel

theorem source026 (et : List Color) :
    (cfmap selected026).map.CcRingTrace (cfcontract selected026)
      (cfring selected026).reverse et ↔
      ContractTrace graph026 marked026 boundary026.reverse et := by
  rw [contractTrace026]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces026 marked026 darts026
      marks026).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces026 marked026 darts026
      marks026 k,hk⟩

theorem prescribed026 :
    (List.finRange 5).map (fun i =>
      (Finset.univ.filter (fun v : Fin 14 =>
        graph026.Adj ⟨9 + i.val,by omega⟩ v)).card) = [7, 5, 5, 6, 5] := by
  decide +kernel

theorem interior026 : ∀ i : Fin 5,
    (⟨9 + i.val,by omega⟩ : Fin 14) ∉ boundary026 := by decide +kernel


def marked324 (x y : Fin 15) : Prop := (x=9 ∧ y=12) ∨ (x=12 ∧ y=9)
instance (x y) : Decidable (marked324 x y) := by unfold marked324; infer_instance

theorem marks324 : ∀ d : Fin 66,
    marked324 (vertex324 d) (vertex324 (table324.map.edge d)) ↔
      d ∈ table324.map.insertE darts324 := by decide +kernel

theorem source324 (et : List Color) :
    (cfmap selected324).map.CcRingTrace (cfcontract selected324)
      (cfring selected324).reverse et ↔
      ContractTrace graph324 marked324 boundary324.reverse et := by
  rw [contractTrace324]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces324 marked324 darts324
      marks324).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces324 marked324 darts324
      marks324 k,hk⟩

theorem prescribed324 :
    (List.finRange 6).map (fun i =>
      (Finset.univ.filter (fun v : Fin 15 =>
        graph324.Adj ⟨9 + i.val,by omega⟩ v)).card) = [8, 5, 5, 5, 5, 5] := by
  decide +kernel

theorem interior324 : ∀ i : Fin 6,
    (⟨9 + i.val,by omega⟩ : Fin 15) ∉ boundary324 := by decide +kernel


def marked327 (x y : Fin 16) : Prop := (x=10 ∧ y=13) ∨ (x=13 ∧ y=10)
instance (x y) : Decidable (marked327 x y) := by unfold marked327; infer_instance

theorem marks327 : ∀ d : Fin 70,
    marked327 (vertex327 d) (vertex327 (table327.map.edge d)) ↔
      d ∈ table327.map.insertE darts327 := by decide +kernel

theorem source327 (et : List Color) :
    (cfmap selected327).map.CcRingTrace (cfcontract selected327)
      (cfring selected327).reverse et ↔
      ContractTrace graph327 marked327 boundary327.reverse et := by
  rw [contractTrace327]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces327 marked327 darts327
      marks327).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces327 marked327 darts327
      marks327 k,hk⟩

theorem prescribed327 :
    (List.finRange 6).map (fun i =>
      (Finset.univ.filter (fun v : Fin 16 =>
        graph327.Adj ⟨10 + i.val,by omega⟩ v)).card) = [8, 5, 5, 5, 6, 5] := by
  decide +kernel

theorem interior327 : ∀ i : Fin 6,
    (⟨10 + i.val,by omega⟩ : Fin 16) ∉ boundary327 := by decide +kernel


def marked567 (x y : Fin 17) : Prop := (x=10 ∧ y=14) ∨ (x=14 ∧ y=10)
instance (x y) : Decidable (marked567 x y) := by unfold marked567; infer_instance

theorem marks567 : ∀ d : Fin 76,
    marked567 (vertex567 d) (vertex567 (table567.map.edge d)) ↔
      d ∈ table567.map.insertE darts567 := by decide +kernel

theorem source567 (et : List Color) :
    (cfmap selected567).map.CcRingTrace (cfcontract selected567)
      (cfring selected567).reverse et ↔
      ContractTrace graph567 marked567 boundary567.reverse et := by
  rw [contractTrace567]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces567 marked567 darts567
      marks567).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces567 marked567 darts567
      marks567 k,hk⟩

theorem prescribed567 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 17 =>
        graph567.Adj ⟨10 + i.val,by omega⟩ v)).card) = [9, 5, 5, 5, 5, 5, 5] := by
  decide +kernel

theorem interior567 : ∀ i : Fin 7,
    (⟨10 + i.val,by omega⟩ : Fin 17) ∉ boundary567 := by decide +kernel


def marked570 (x y : Fin 18) : Prop := (x=11 ∧ y=15) ∨ (x=15 ∧ y=11)
instance (x y) : Decidable (marked570 x y) := by unfold marked570; infer_instance

theorem marks570 : ∀ d : Fin 80,
    marked570 (vertex570 d) (vertex570 (table570.map.edge d)) ↔
      d ∈ table570.map.insertE darts570 := by decide +kernel

theorem source570 (et : List Color) :
    (cfmap selected570).map.CcRingTrace (cfcontract selected570)
      (cfring selected570).reverse et ↔
      ContractTrace graph570 marked570 boundary570.reverse et := by
  rw [contractTrace570]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces570 marked570 darts570
      marks570).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces570 marked570 darts570
      marks570 k,hk⟩

theorem prescribed570 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 18 =>
        graph570.Adj ⟨11 + i.val,by omega⟩ v)).card) = [9, 5, 5, 5, 5, 6, 5] := by
  decide +kernel

theorem interior570 : ∀ i : Fin 7,
    (⟨11 + i.val,by omega⟩ : Fin 18) ∉ boundary570 := by decide +kernel


def marked622 (x y : Fin 19) : Prop := (x=11 ∧ y=16) ∨ (x=16 ∧ y=11)
instance (x y) : Decidable (marked622 x y) := by unfold marked622; infer_instance

theorem marks622 : ∀ d : Fin 86,
    marked622 (vertex622 d) (vertex622 (table622.map.edge d)) ↔
      d ∈ table622.map.insertE darts622 := by decide +kernel

theorem source622 (et : List Color) :
    (cfmap selected622).map.CcRingTrace (cfcontract selected622)
      (cfring selected622).reverse et ↔
      ContractTrace graph622 marked622 boundary622.reverse et := by
  rw [contractTrace622]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces622 marked622 darts622
      marks622).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces622 marked622 darts622
      marks622 k,hk⟩

theorem prescribed622 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 19 =>
        graph622.Adj ⟨11 + i.val,by omega⟩ v)).card) = [10, 5, 5, 5, 5, 5, 5, 5] := by
  decide +kernel

theorem interior622 : ∀ i : Fin 8,
    (⟨11 + i.val,by omega⟩ : Fin 19) ∉ boundary622 := by decide +kernel


def marked623 (x y : Fin 20) : Prop := (x=12 ∧ y=17) ∨ (x=17 ∧ y=12)
instance (x y) : Decidable (marked623 x y) := by unfold marked623; infer_instance

theorem marks623 : ∀ d : Fin 90,
    marked623 (vertex623 d) (vertex623 (table623.map.edge d)) ↔
      d ∈ table623.map.insertE darts623 := by decide +kernel

theorem source623 (et : List Color) :
    (cfmap selected623).map.CcRingTrace (cfcontract selected623)
      (cfring selected623).reverse et ↔
      ContractTrace graph623 marked623 boundary623.reverse et := by
  rw [contractTrace623]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces623 marked623 darts623
      marks623).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces623 marked623 darts623
      marks623 k,hk⟩

theorem prescribed623 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 20 =>
        graph623.Adj ⟨12 + i.val,by omega⟩ v)).card) = [10, 5, 5, 5, 5, 5, 6, 5] := by
  decide +kernel

theorem interior623 : ∀ i : Fin 8,
    (⟨12 + i.val,by omega⟩ : Fin 20) ∉ boundary623 := by decide +kernel


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def relabel024_026 : Fin 14 ≃ Fin 14 where
  toFun := ConfigurationTable.lookup "ABCDEFHIJKLMNG"
  invFun := ConfigurationTable.lookup "ABCDEFNGHIJKLM"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion024_026 : (subdivide graph024 5 6 11) ≃g graph026 where
  toEquiv := (finSuccEquiv' (13 : Fin 14)).symm.trans relabel024_026
  map_rel_iff' := by decide +kernel

theorem triangle024_026 :
    (32 : Fin 56) ∈ ring024 ∧
      table024.map.edge 32 = 33 ∧
      IsCyclicChain (fun x y => y = table024.map.node x) [33, 41, 34] ∧
      [33, 41, 34].map vertex024 = [6, 11, 5] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks024_026 : ∀ x y : Option (Fin 13),
    lifted marked024 x y ↔ marked026 (insertion024_026 x) (insertion024_026 y) := by
  decide +kernel

def tail024_026 : List (Fin 13) := [7, 0, 1, 2, 3, 4]
theorem lower024_026 : boundary024.reverse.rotate 5 =
    5 :: 6 :: tail024_026 := by decide +kernel
theorem upper024_026 :
    ((BoundaryTriangleRepair.ports (5 : Fin 13) 6 tail024_026).map
      insertion024_026).reverse.rotate 2 = boundary026.reverse := by
  decide +kernel

/-- The selected interior edge and the complete field survive the degree step. -/
theorem descend024_026
    (repair : RepairsContract graph026 marked026 boundary026.reverse) :
    RepairsContract graph024 marked024 boundary024.reverse := by
  apply rotate_back _ _ _ 5
  rw [lower024_026]
  apply descent graph024 marked024 5 6 11 tail024_026
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion024_026
    (lifted marked024) marked026 marks024_026
    _ _ 2 upper024_026 repair


def relabel324_327 : Fin 16 ≃ Fin 16 where
  toFun := ConfigurationTable.lookup "ABCDEFGIJKLMNOPH"
  invFun := ConfigurationTable.lookup "ABCDEFGPHIJKLMNO"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion324_327 : (subdivide graph324 6 7 13) ≃g graph327 where
  toEquiv := (finSuccEquiv' (15 : Fin 16)).symm.trans relabel324_327
  map_rel_iff' := by decide +kernel

theorem triangle324_327 :
    (38 : Fin 66) ∈ ring324 ∧
      table324.map.edge 38 = 39 ∧
      IsCyclicChain (fun x y => y = table324.map.node x) [39, 47, 40] ∧
      [39, 47, 40].map vertex324 = [7, 13, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks324_327 : ∀ x y : Option (Fin 15),
    lifted marked324 x y ↔ marked327 (insertion324_327 x) (insertion324_327 y) := by
  decide +kernel

def tail324_327 : List (Fin 15) := [8, 0, 1, 2, 3, 4, 5]
theorem lower324_327 : boundary324.reverse.rotate 6 =
    6 :: 7 :: tail324_327 := by decide +kernel
theorem upper324_327 :
    ((BoundaryTriangleRepair.ports (6 : Fin 15) 7 tail324_327).map
      insertion324_327).reverse.rotate 3 = boundary327.reverse := by
  decide +kernel

/-- The selected interior edge and the complete field survive the degree step. -/
theorem descend324_327
    (repair : RepairsContract graph327 marked327 boundary327.reverse) :
    RepairsContract graph324 marked324 boundary324.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower324_327]
  apply descent graph324 marked324 6 7 13 tail324_327
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion324_327
    (lifted marked324) marked327 marks324_327
    _ _ 3 upper324_327 repair


def relabel567_570 : Fin 18 ≃ Fin 18 where
  toFun := ConfigurationTable.lookup "ABCDEFGHJKLMNOPQRI"
  invFun := ConfigurationTable.lookup "ABCDEFGHRIJKLMNOPQ"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion567_570 : (subdivide graph567 7 8 15) ≃g graph570 where
  toEquiv := (finSuccEquiv' (17 : Fin 18)).symm.trans relabel567_570
  map_rel_iff' := by decide +kernel

theorem triangle567_570 :
    (44 : Fin 76) ∈ ring567 ∧
      table567.map.edge 44 = 45 ∧
      IsCyclicChain (fun x y => y = table567.map.node x) [45, 53, 46] ∧
      [45, 53, 46].map vertex567 = [8, 15, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks567_570 : ∀ x y : Option (Fin 17),
    lifted marked567 x y ↔ marked570 (insertion567_570 x) (insertion567_570 y) := by
  decide +kernel

def tail567_570 : List (Fin 17) := [9, 0, 1, 2, 3, 4, 5, 6]
theorem lower567_570 : boundary567.reverse.rotate 7 =
    7 :: 8 :: tail567_570 := by decide +kernel
theorem upper567_570 :
    ((BoundaryTriangleRepair.ports (7 : Fin 17) 8 tail567_570).map
      insertion567_570).reverse.rotate 4 = boundary570.reverse := by
  decide +kernel

/-- The selected interior edge and the complete field survive the degree step. -/
theorem descend567_570
    (repair : RepairsContract graph570 marked570 boundary570.reverse) :
    RepairsContract graph567 marked567 boundary567.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower567_570]
  apply descent graph567 marked567 7 8 15 tail567_570
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion567_570
    (lifted marked567) marked570 marks567_570
    _ _ 4 upper567_570 repair


def relabel622_623 : Fin 20 ≃ Fin 20 where
  toFun := ConfigurationTable.lookup "ABCDEFGHIKLMNOPQRSTJ"
  invFun := ConfigurationTable.lookup "ABCDEFGHITJKLMNOPQRS"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion622_623 : (subdivide graph622 8 9 17) ≃g graph623 where
  toEquiv := (finSuccEquiv' (19 : Fin 20)).symm.trans relabel622_623
  map_rel_iff' := by decide +kernel

theorem triangle622_623 :
    (50 : Fin 86) ∈ ring622 ∧
      table622.map.edge 50 = 51 ∧
      IsCyclicChain (fun x y => y = table622.map.node x) [51, 59, 52] ∧
      [51, 59, 52].map vertex622 = [9, 17, 8] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks622_623 : ∀ x y : Option (Fin 19),
    lifted marked622 x y ↔ marked623 (insertion622_623 x) (insertion622_623 y) := by
  decide +kernel

def tail622_623 : List (Fin 19) := [10, 0, 1, 2, 3, 4, 5, 6, 7]
theorem lower622_623 : boundary622.reverse.rotate 8 =
    8 :: 9 :: tail622_623 := by decide +kernel
theorem upper622_623 :
    ((BoundaryTriangleRepair.ports (8 : Fin 19) 9 tail622_623).map
      insertion622_623).reverse.rotate 5 = boundary623.reverse := by
  decide +kernel

/-- The selected interior edge and the complete field survive the degree step. -/
theorem descend622_623
    (repair : RepairsContract graph623 marked623 boundary623.reverse) :
    RepairsContract graph622 marked622 boundary622.reverse := by
  apply rotate_back _ _ _ 8
  rw [lower622_623]
  apply descent graph622 marked622 8 9 17 tail622_623
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion622_623
    (lifted marked622) marked623 marks622_623
    _ _ 5 upper622_623 repair


theorem base026 : CfReducible selected026 := by
  change CfReducible cf026
  exact Bulk.Cfg025.reducible 25 (by decide) (by decide)

theorem repair026 : RepairsContract graph026 marked026 boundary026.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base026.coclosure et ((source026 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace026 es).mp hs,ho⟩

theorem repair024 : RepairsContract graph024 marked024 boundary024.reverse :=
  descend024_026 repair026

theorem reducible024 : CfReducible selected024 := by
  refine ⟨valid024,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair024 et ((source024 et).mp ht) outside closed start
  exact ⟨es,(ringTrace024 es).mpr hs,ho⟩


theorem base327 : CfReducible selected327 := by
  change CfReducible cf327
  exact Bulk.Cfg326.reducible 326 (by decide) (by decide)

theorem repair327 : RepairsContract graph327 marked327 boundary327.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base327.coclosure et ((source327 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace327 es).mp hs,ho⟩

theorem repair324 : RepairsContract graph324 marked324 boundary324.reverse :=
  descend324_327 repair327

theorem reducible324 : CfReducible selected324 := by
  refine ⟨valid324,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair324 et ((source324 et).mp ht) outside closed start
  exact ⟨es,(ringTrace324 es).mpr hs,ho⟩


theorem base570 : CfReducible selected570 := by
  change CfReducible cf570
  exact Bulk.Cfg569.reducible 569 (by decide) (by decide)

theorem repair570 : RepairsContract graph570 marked570 boundary570.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base570.coclosure et ((source570 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace570 es).mp hs,ho⟩

theorem repair567 : RepairsContract graph567 marked567 boundary567.reverse :=
  descend567_570 repair570

theorem reducible567 : CfReducible selected567 := by
  refine ⟨valid567,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair567 et ((source567 et).mp ht) outside closed start
  exact ⟨es,(ringTrace567 es).mpr hs,ho⟩


theorem base623 : CfReducible selected623 := by
  change CfReducible cf623
  exact Bulk.Cfg622.reducible 622 (by decide) (by decide)

theorem repair623 : RepairsContract graph623 marked623 boundary623.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base623.coclosure et ((source623 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace623 es).mp hs,ho⟩

theorem repair622 : RepairsContract graph622 marked622 boundary622.reverse :=
  descend622_623 repair623

theorem reducible622 : CfReducible selected622 := by
  refine ⟨valid622,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair622 et ((source622 et).mp ht) outside closed start
  exact ⟨es,(ringTrace622 es).mpr hs,ho⟩


end FourColor.FanDegreeContractRepair
