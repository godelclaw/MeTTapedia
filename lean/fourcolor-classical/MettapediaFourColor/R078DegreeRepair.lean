import MettapediaFourColor.R078DegreeInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Grp11_01
import FourColor.Bulk.Cfg.Grp12_07

/-!
# Prescribed-degree sharing on the R078 embedded core

4 native members inherit 3 retained generator repairs through
boundary-triangle operations. The exact graphs, selected edges and ordered
boundary use one complete field and one shared exterior at each operation.
All lower independent original repair certificates are excluded by the audit.
-/

namespace FourColor.R078DegreeRepair

open Color R078DegreeInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked344 (x y : Fin 18) : Prop :=
  (x=10 ∧ y=15) ∨ (x=15 ∧ y=10)
instance (x y) : Decidable (marked344 x y) := by unfold marked344; infer_instance

theorem marks344 : ∀ d : Fin 82,
    marked344 (vertex344 d) (vertex344 (table344.map.edge d)) ↔
      d ∈ table344.map.insertE darts344 := by decide +kernel

theorem source344 (et : List Color) :
    (cfmap selected344).map.CcRingTrace (cfcontract selected344)
      (cfring selected344).reverse et ↔
      ContractTrace graph344 marked344 boundary344.reverse et := by
  rw [contractTrace344]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces344 marked344 darts344
      marks344).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces344 marked344 darts344
      marks344 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed344 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 18 =>
        graph344.Adj ⟨10 + i.val,by omega⟩ v)).card) = [8, 5, 5, 5, 5, 6, 5, 6] := by
  decide +kernel

theorem interior344 : ∀ i : Fin 8,
    (⟨10 + i.val,by omega⟩ : Fin 18) ∉ boundary344 := by decide +kernel


def marked363 (x y : Fin 19) : Prop :=
  (x=11 ∧ y=14) ∨ (x=14 ∧ y=11)
instance (x y) : Decidable (marked363 x y) := by unfold marked363; infer_instance

theorem marks363 : ∀ d : Fin 86,
    marked363 (vertex363 d) (vertex363 (table363.map.edge d)) ↔
      d ∈ table363.map.insertE darts363 := by decide +kernel

theorem source363 (et : List Color) :
    (cfmap selected363).map.CcRingTrace (cfcontract selected363)
      (cfring selected363).reverse et ↔
      ContractTrace graph363 marked363 boundary363.reverse et := by
  rw [contractTrace363]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces363 marked363 darts363
      marks363).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces363 marked363 darts363
      marks363 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed363 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 19 =>
        graph363.Adj ⟨11 + i.val,by omega⟩ v)).card) = [8, 5, 5, 6, 5, 6, 5, 6] := by
  decide +kernel

theorem interior363 : ∀ i : Fin 8,
    (⟨11 + i.val,by omega⟩ : Fin 19) ∉ boundary363 := by decide +kernel


def marked368 (x y : Fin 19) : Prop :=
  (x=11 ∧ y=16) ∨ (x=16 ∧ y=11)
instance (x y) : Decidable (marked368 x y) := by unfold marked368; infer_instance

theorem marks368 : ∀ d : Fin 86,
    marked368 (vertex368 d) (vertex368 (table368.map.edge d)) ↔
      d ∈ table368.map.insertE darts368 := by decide +kernel

theorem source368 (et : List Color) :
    (cfmap selected368).map.CcRingTrace (cfcontract selected368)
      (cfring selected368).reverse et ↔
      ContractTrace graph368 marked368 boundary368.reverse et := by
  rw [contractTrace368]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces368 marked368 darts368
      marks368).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces368 marked368 darts368
      marks368 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed368 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 19 =>
        graph368.Adj ⟨11 + i.val,by omega⟩ v)).card) = [8, 5, 6, 5, 5, 6, 5, 6] := by
  decide +kernel

theorem interior368 : ∀ i : Fin 8,
    (⟨11 + i.val,by omega⟩ : Fin 19) ∉ boundary368 := by decide +kernel


def marked424 (x y : Fin 19) : Prop :=
  (x=11 ∧ y=14) ∨ (x=14 ∧ y=11)
instance (x y) : Decidable (marked424 x y) := by unfold marked424; infer_instance

theorem marks424 : ∀ d : Fin 86,
    marked424 (vertex424 d) (vertex424 (table424.map.edge d)) ↔
      d ∈ table424.map.insertE darts424 := by decide +kernel

theorem source424 (et : List Color) :
    (cfmap selected424).map.CcRingTrace (cfcontract selected424)
      (cfring selected424).reverse et ↔
      ContractTrace graph424 marked424 boundary424.reverse et := by
  rw [contractTrace424]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces424 marked424 darts424
      marks424).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces424 marked424 darts424
      marks424 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed424 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 19 =>
        graph424.Adj ⟨11 + i.val,by omega⟩ v)).card) = [8, 5, 5, 7, 5, 6, 5, 5] := by
  decide +kernel

theorem interior424 : ∀ i : Fin 8,
    (⟨11 + i.val,by omega⟩ : Fin 19) ∉ boundary424 := by decide +kernel


def marked425 (x y : Fin 19) : Prop :=
  (x=11 ∧ y=14) ∨ (x=14 ∧ y=11)
instance (x y) : Decidable (marked425 x y) := by unfold marked425; infer_instance

theorem marks425 : ∀ d : Fin 86,
    marked425 (vertex425 d) (vertex425 (table425.map.edge d)) ↔
      d ∈ table425.map.insertE darts425 := by decide +kernel

theorem source425 (et : List Color) :
    (cfmap selected425).map.CcRingTrace (cfcontract selected425)
      (cfring selected425).reverse et ↔
      ContractTrace graph425 marked425 boundary425.reverse et := by
  rw [contractTrace425]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces425 marked425 darts425
      marks425).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces425 marked425 darts425
      marks425 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed425 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 19 =>
        graph425.Adj ⟨11 + i.val,by omega⟩ v)).card) = [8, 5, 5, 7, 5, 5, 6, 5] := by
  decide +kernel

theorem interior425 : ∀ i : Fin 8,
    (⟨11 + i.val,by omega⟩ : Fin 19) ∉ boundary425 := by decide +kernel


def marked451 (x y : Fin 20) : Prop :=
  (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked451 x y) := by unfold marked451; infer_instance

theorem marks451 : ∀ d : Fin 90,
    marked451 (vertex451 d) (vertex451 (table451.map.edge d)) ↔
      d ∈ table451.map.insertE darts451 := by decide +kernel

theorem source451 (et : List Color) :
    (cfmap selected451).map.CcRingTrace (cfcontract selected451)
      (cfring selected451).reverse et ↔
      ContractTrace graph451 marked451 boundary451.reverse et := by
  rw [contractTrace451]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces451 marked451 darts451
      marks451).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces451 marked451 darts451
      marks451 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed451 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 20 =>
        graph451.Adj ⟨12 + i.val,by omega⟩ v)).card) = [8, 5, 5, 7, 5, 6, 5, 6] := by
  decide +kernel

theorem interior451 : ∀ i : Fin 8,
    (⟨12 + i.val,by omega⟩ : Fin 20) ∉ boundary451 := by decide +kernel


def marked453 (x y : Fin 20) : Prop :=
  (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked453 x y) := by unfold marked453; infer_instance

theorem marks453 : ∀ d : Fin 90,
    marked453 (vertex453 d) (vertex453 (table453.map.edge d)) ↔
      d ∈ table453.map.insertE darts453 := by decide +kernel

theorem source453 (et : List Color) :
    (cfmap selected453).map.CcRingTrace (cfcontract selected453)
      (cfring selected453).reverse et ↔
      ContractTrace graph453 marked453 boundary453.reverse et := by
  rw [contractTrace453]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces453 marked453 darts453
      marks453).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces453 marked453 darts453
      marks453 k,hk⟩

/-- Count the actual neighbours of each of the 8 interior vertices. -/
theorem prescribed453 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 20 =>
        graph453.Adj ⟨12 + i.val,by omega⟩ v)).card) = [8, 5, 5, 7, 5, 6, 6, 5] := by
  decide +kernel

theorem interior453 : ∀ i : Fin 8,
    (⟨12 + i.val,by omega⟩ : Fin 20) ∉ boundary453 := by decide +kernel


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def relabel344_368 : Fin 19 ≃ Fin 19 where
  toFun := ConfigurationTable.lookup "ABCDEFHIJKLMNOPQRSG"
  invFun := ConfigurationTable.lookup "ABCDEFSGHIJKLMNOPQR"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion344_368 : (subdivide graph344 6 5 12) ≃g graph368 where
  toEquiv := (finSuccEquiv' (18 : Fin 19)).symm.trans relabel344_368
  map_rel_iff' := by decide +kernel

theorem triangle344_368 :
    (36 : Fin 82) ∈ ring344 ∧ table344.map.edge 36 = 37 ∧
      IsCyclicChain (fun x y => y = table344.map.node x) [37, 57, 38] ∧
      [37, 57, 38].map vertex344 = [5, 12, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks344_368 : ∀ x y : Option (Fin 18),
    lifted marked344 x y ↔ marked368 (insertion344_368 x) (insertion344_368 y) := by
  decide +kernel

def tail344_368 : List (Fin 18) := [4, 3, 2, 1, 0, 9, 8, 7]

theorem lower344_368 : boundary344.reverse.rotate 4 =
    6 :: 5 :: tail344_368 := by decide +kernel

theorem upper344_368 :
    ((BoundaryTriangleRepair.ports (6 : Fin 18) 5 tail344_368).map
      insertion344_368).rotate 7 = boundary368.reverse := by
  decide +kernel

theorem descend344_368
    (repair : RepairsContract graph368 marked368 boundary368.reverse) :
    RepairsContract graph344 marked344 boundary344.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower344_368]
  apply descent graph344 marked344 6 5 12 tail344_368
    (by decide +kernel) (by decide +kernel)
  exact transport insertion344_368
    (lifted marked344) marked368 marks344_368
    _ _ 7 upper344_368 repair


def relabel363_451 : Fin 20 ≃ Fin 20 where
  toFun := ConfigurationTable.lookup "ABCDEFHIJKLMNOPQRSTG"
  invFun := ConfigurationTable.lookup "ABCDEFTGHIJKLMNOPQRS"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion363_451 : (subdivide graph363 6 5 14) ≃g graph451 where
  toEquiv := (finSuccEquiv' (19 : Fin 20)).symm.trans relabel363_451
  map_rel_iff' := by decide +kernel

theorem triangle363_451 :
    (38 : Fin 86) ∈ ring363 ∧ table363.map.edge 38 = 39 ∧
      IsCyclicChain (fun x y => y = table363.map.node x) [39, 49, 40] ∧
      [39, 49, 40].map vertex363 = [5, 14, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks363_451 : ∀ x y : Option (Fin 19),
    lifted marked363 x y ↔ marked451 (insertion363_451 x) (insertion363_451 y) := by
  decide +kernel

def tail363_451 : List (Fin 19) := [4, 3, 2, 1, 0, 10, 9, 8, 7]

theorem lower363_451 : boundary363.reverse.rotate 5 =
    6 :: 5 :: tail363_451 := by decide +kernel

theorem upper363_451 :
    ((BoundaryTriangleRepair.ports (6 : Fin 19) 5 tail363_451).map
      insertion363_451).reverse.rotate 2 = boundary451.reverse := by
  decide +kernel

theorem descend363_451
    (repair : RepairsContract graph451 marked451 boundary451.reverse) :
    RepairsContract graph363 marked363 boundary363.reverse := by
  apply rotate_back _ _ _ 5
  rw [lower363_451]
  apply descent graph363 marked363 6 5 14 tail363_451
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion363_451
    (lifted marked363) marked451 marks363_451
    _ _ 2 upper363_451 repair


def relabel424_453 : Fin 20 ≃ Fin 20 where
  toFun := ConfigurationTable.lookup "ABCDFGHIJKLMNOPQRSTE"
  invFun := ConfigurationTable.lookup "ABCDTEFGHIJKLMNOPQRS"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion424_453 : (subdivide graph424 3 4 17) ≃g graph453 where
  toEquiv := (finSuccEquiv' (19 : Fin 20)).symm.trans relabel424_453
  map_rel_iff' := by decide +kernel

theorem triangle424_453 :
    (47 : Fin 86) ∈ ring424 ∧ table424.map.edge 47 = 46 ∧
      IsCyclicChain (fun x y => y = table424.map.node x) [46, 45, 48] ∧
      [46, 45, 48].map vertex424 = [4, 17, 3] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks424_453 : ∀ x y : Option (Fin 19),
    lifted marked424 x y ↔ marked453 (insertion424_453 x) (insertion424_453 y) := by
  decide +kernel

def tail424_453 : List (Fin 19) := [5, 6, 7, 8, 9, 10, 0, 1, 2]

theorem lower424_453 : boundary424.reverse.rotate 5 =
    3 :: 4 :: tail424_453 := by decide +kernel

theorem upper424_453 :
    ((BoundaryTriangleRepair.ports (3 : Fin 19) 4 tail424_453).map
      insertion424_453).rotate 7 = boundary453.reverse := by
  decide +kernel

theorem descend424_453
    (repair : RepairsContract graph453 marked453 boundary453.reverse) :
    RepairsContract graph424 marked424 boundary424.reverse := by
  apply rotate_back _ _ _ 5
  rw [lower424_453]
  apply descent graph424 marked424 3 4 17 tail424_453
    (by decide +kernel) (by decide +kernel)
  exact transport insertion424_453
    (lifted marked424) marked453 marks424_453
    _ _ 7 upper424_453 repair


def relabel425_453 : Fin 20 ≃ Fin 20 where
  toFun := ConfigurationTable.lookup "ACDEFGHIJKLMNOPQRSTB"
  invFun := ConfigurationTable.lookup "ATBCDEFGHIJKLMNOPQRS"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion425_453 : (subdivide graph425 0 1 16) ≃g graph453 where
  toEquiv := (finSuccEquiv' (19 : Fin 20)).symm.trans relabel425_453
  map_rel_iff' := by decide +kernel

theorem triangle425_453 :
    (42 : Fin 86) ∈ ring425 ∧ table425.map.edge 42 = 43 ∧
      IsCyclicChain (fun x y => y = table425.map.node x) [43, 57, 44] ∧
      [43, 57, 44].map vertex425 = [1, 16, 0] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks425_453 : ∀ x y : Option (Fin 19),
    lifted marked425 x y ↔ marked453 (insertion425_453 x) (insertion425_453 y) := by
  decide +kernel

def tail425_453 : List (Fin 19) := [2, 3, 4, 5, 6, 7, 8, 9, 10]

theorem lower425_453 : boundary425.reverse.rotate 2 =
    0 :: 1 :: tail425_453 := by decide +kernel

theorem upper425_453 :
    ((BoundaryTriangleRepair.ports (0 : Fin 19) 1 tail425_453).map
      insertion425_453).rotate 10 = boundary453.reverse := by
  decide +kernel

theorem descend425_453
    (repair : RepairsContract graph453 marked453 boundary453.reverse) :
    RepairsContract graph425 marked425 boundary425.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower425_453]
  apply descent graph425 marked425 0 1 16 tail425_453
    (by decide +kernel) (by decide +kernel)
  exact transport insertion425_453
    (lifted marked425) marked453 marks425_453
    _ _ 10 upper425_453 repair


theorem base368 : CfReducible selected368 := by
  change CfReducible cf368
  exact Bulk.Cfg367.reducible 367 (by decide) (by decide)

theorem repair368 : RepairsContract graph368 marked368 boundary368.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base368.coclosure et ((source368 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace368 es).mp hs,ho⟩


theorem base451 : CfReducible selected451 := by
  change CfReducible cf451
  exact Bulk.Cfg450.reducible 450 (by decide) (by decide)

theorem repair451 : RepairsContract graph451 marked451 boundary451.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base451.coclosure et ((source451 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace451 es).mp hs,ho⟩


theorem base453 : CfReducible selected453 := by
  change CfReducible cf453
  exact Bulk.Cfg452.reducible 452 (by decide) (by decide)

theorem repair453 : RepairsContract graph453 marked453 boundary453.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base453.coclosure et ((source453 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace453 es).mp hs,ho⟩


theorem repair344 : RepairsContract graph344 marked344 boundary344.reverse :=
  descend344_368 repair368

theorem reducible344 : CfReducible selected344 := by
  refine ⟨valid344,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair344 et ((source344 et).mp ht) outside closed start
  exact ⟨es,(ringTrace344 es).mpr hs,ho⟩


theorem repair363 : RepairsContract graph363 marked363 boundary363.reverse :=
  descend363_451 repair451

theorem reducible363 : CfReducible selected363 := by
  refine ⟨valid363,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair363 et ((source363 et).mp ht) outside closed start
  exact ⟨es,(ringTrace363 es).mpr hs,ho⟩


theorem repair424 : RepairsContract graph424 marked424 boundary424.reverse :=
  descend424_453 repair453

theorem reducible424 : CfReducible selected424 := by
  refine ⟨valid424,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair424 et ((source424 et).mp ht) outside closed start
  exact ⟨es,(ringTrace424 es).mpr hs,ho⟩


theorem repair425 : RepairsContract graph425 marked425 boundary425.reverse :=
  descend425_453 repair453

theorem reducible425 : CfReducible selected425 := by
  refine ⟨valid425,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair425 et ((source425 et).mp ht) outside closed start
  exact ⟨es,(ringTrace425 es).mpr hs,ho⟩


/-- The inner core vertex has no neighbour in the exterior attachment ring. -/
theorem central344 (x : Fin 18) :
    graph344.Adj 14 x ↔ x ∈ ([10, 13, 15, 16, 17] : List (Fin 18)) := by
  revert x
  decide +kernel

/-- The inner core vertex has no neighbour in the exterior attachment ring. -/
theorem central363 (x : Fin 19) :
    graph363.Adj 15 x ↔ x ∈ ([11, 14, 16, 17, 18] : List (Fin 19)) := by
  revert x
  decide +kernel

/-- The inner core vertex has no neighbour in the exterior attachment ring. -/
theorem central368 (x : Fin 19) :
    graph368.Adj 15 x ↔ x ∈ ([11, 14, 16, 17, 18] : List (Fin 19)) := by
  revert x
  decide +kernel

/-- The inner core vertex has no neighbour in the exterior attachment ring. -/
theorem central424 (x : Fin 19) :
    graph424.Adj 15 x ↔ x ∈ ([11, 14, 16, 17, 18] : List (Fin 19)) := by
  revert x
  decide +kernel

/-- The inner core vertex has no neighbour in the exterior attachment ring. -/
theorem central425 (x : Fin 19) :
    graph425.Adj 15 x ↔ x ∈ ([11, 14, 16, 17, 18] : List (Fin 19)) := by
  revert x
  decide +kernel

/-- The inner core vertex has no neighbour in the exterior attachment ring. -/
theorem central451 (x : Fin 20) :
    graph451.Adj 16 x ↔ x ∈ ([12, 15, 17, 18, 19] : List (Fin 20)) := by
  revert x
  decide +kernel

/-- The inner core vertex has no neighbour in the exterior attachment ring. -/
theorem central453 (x : Fin 20) :
    graph453.Adj 16 x ↔ x ∈ ([12, 15, 17, 18, 19] : List (Fin 20)) := by
  revert x
  decide +kernel

end FourColor.R078DegreeRepair
