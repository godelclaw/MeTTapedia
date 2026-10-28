import MettapediaFourColor.R101DegreeInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Hyb393
import FourColor.Bulk.Cfg.Grp13_10
import FourColor.Bulk.Cfg.Grp13_15

/-!
# Prescribed-degree sharing on the R101 embedded core

Six members use the existing boundary-triangle law. R362 consumes
R377 with the contract transported from R394, preserving one complete
assignment and exterior through both operations. R413 also uses the
exact joint boundary-reflection law. The six lower original certificates are not used.

R360 retains its original certificate. This attempted R394 inheritance
forces the ends of an uncontracted boundary edge equal; its decoder
rejects the contract and its complete assignment type is empty.
-/

namespace FourColor.R101DegreeRepair

open Color R101DegreeInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked101 (x y : Fin 21) : Prop :=
  (x=0 ∧ y=18) ∨ (x=18 ∧ y=0) ∨
  (x=2 ∧ y=18) ∨ (x=18 ∧ y=2) ∨
  (x=17 ∧ y=18) ∨ (x=18 ∧ y=17)
instance (x y) : Decidable (marked101 x y) := by unfold marked101; infer_instance

theorem marks101 : ∀ d : Fin 94,
    marked101 (vertex101 d) (vertex101 (table101.map.edge d)) ↔
      d ∈ table101.map.insertE darts101 := by decide +kernel

theorem source101 (et : List Color) :
    (cfmap selected101).map.CcRingTrace (cfcontract selected101)
      (cfring selected101).reverse et ↔
      ContractTrace graph101 marked101 boundary101.reverse et := by
  rw [contractTrace101]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces101 marked101 darts101
      marks101).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces101 marked101 darts101
      marks101 k,hk⟩

/-- Count the actual neighbours of each of the eight interior vertices. -/
theorem prescribed101 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 21 =>
        graph101.Adj ⟨13 + i.val,by omega⟩ v)).card) = [6, 5, 6, 6, 7, 6, 6, 5] := by
  decide +kernel

theorem interior101 : ∀ i : Fin 8,
    (⟨13 + i.val,by omega⟩ : Fin 21) ∉ boundary101 := by decide +kernel


def marked360 (x y : Fin 20) : Prop :=
  (x=0 ∧ y=17) ∨ (x=17 ∧ y=0) ∨
  (x=1 ∧ y=17) ∨ (x=17 ∧ y=1) ∨
  (x=16 ∧ y=17) ∨ (x=17 ∧ y=16)
instance (x y) : Decidable (marked360 x y) := by unfold marked360; infer_instance

theorem marks360 : ∀ d : Fin 90,
    marked360 (vertex360 d) (vertex360 (table360.map.edge d)) ↔
      d ∈ table360.map.insertE darts360 := by decide +kernel

theorem source360 (et : List Color) :
    (cfmap selected360).map.CcRingTrace (cfcontract selected360)
      (cfring selected360).reverse et ↔
      ContractTrace graph360 marked360 boundary360.reverse et := by
  rw [contractTrace360]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces360 marked360 darts360
      marks360).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces360 marked360 darts360
      marks360 k,hk⟩

/-- Count the actual neighbours of each of the eight interior vertices. -/
theorem prescribed360 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 20 =>
        graph360.Adj ⟨12 + i.val,by omega⟩ v)).card) = [6, 5, 6, 6, 8, 5, 5, 5] := by
  decide +kernel

theorem interior360 : ∀ i : Fin 8,
    (⟨12 + i.val,by omega⟩ : Fin 20) ∉ boundary360 := by decide +kernel


def marked362 (x y : Fin 20) : Prop :=
  (x=0 ∧ y=17) ∨ (x=17 ∧ y=0) ∨
  (x=2 ∧ y=17) ∨ (x=17 ∧ y=2) ∨
  (x=16 ∧ y=17) ∨ (x=17 ∧ y=16)
instance (x y) : Decidable (marked362 x y) := by unfold marked362; infer_instance

theorem marks362 : ∀ d : Fin 90,
    marked362 (vertex362 d) (vertex362 (table362.map.edge d)) ↔
      d ∈ table362.map.insertE darts362 := by decide +kernel

theorem source362 (et : List Color) :
    (cfmap selected362).map.CcRingTrace (cfcontract selected362)
      (cfring selected362).reverse et ↔
      ContractTrace graph362 marked362 boundary362.reverse et := by
  rw [contractTrace362]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces362 marked362 darts362
      marks362).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces362 marked362 darts362
      marks362 k,hk⟩

/-- Count the actual neighbours of each of the eight interior vertices. -/
theorem prescribed362 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 20 =>
        graph362.Adj ⟨12 + i.val,by omega⟩ v)).card) = [6, 5, 5, 6, 8, 6, 5, 5] := by
  decide +kernel

theorem interior362 : ∀ i : Fin 8,
    (⟨12 + i.val,by omega⟩ : Fin 20) ∉ boundary362 := by decide +kernel


def marked377 (x y : Fin 21) : Prop :=
  (x=0 ∧ y=18) ∨ (x=18 ∧ y=0) ∨
  (x=2 ∧ y=18) ∨ (x=18 ∧ y=2) ∨
  (x=17 ∧ y=18) ∨ (x=18 ∧ y=17)
instance (x y) : Decidable (marked377 x y) := by unfold marked377; infer_instance

theorem marks377 : ∀ d : Fin 94,
    marked377 (vertex377 d) (vertex377 (table377.map.edge d)) ↔
      d ∈ table377.map.insertE darts377 := by decide +kernel

theorem source377 (et : List Color) :
    (cfmap selected377).map.CcRingTrace (cfcontract selected377)
      (cfring selected377).reverse et ↔
      ContractTrace graph377 marked377 boundary377.reverse et := by
  rw [contractTrace377]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces377 marked377 darts377
      marks377).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces377 marked377 darts377
      marks377 k,hk⟩

/-- Count the actual neighbours of each of the eight interior vertices. -/
theorem prescribed377 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 21 =>
        graph377.Adj ⟨13 + i.val,by omega⟩ v)).card) = [6, 5, 6, 6, 8, 6, 5, 5] := by
  decide +kernel

theorem interior377 : ∀ i : Fin 8,
    (⟨13 + i.val,by omega⟩ : Fin 21) ∉ boundary377 := by decide +kernel


def marked394 (x y : Fin 22) : Prop :=
  (x=0 ∧ y=19) ∨ (x=19 ∧ y=0) ∨
  (x=2 ∧ y=19) ∨ (x=19 ∧ y=2) ∨
  (x=18 ∧ y=19) ∨ (x=19 ∧ y=18)
instance (x y) : Decidable (marked394 x y) := by unfold marked394; infer_instance

theorem marks394 : ∀ d : Fin 98,
    marked394 (vertex394 d) (vertex394 (table394.map.edge d)) ↔
      d ∈ table394.map.insertE darts394 := by decide +kernel

theorem source394 (et : List Color) :
    (cfmap selected394).map.CcRingTrace (cfcontract selected394)
      (cfring selected394).reverse et ↔
      ContractTrace graph394 marked394 boundary394.reverse et := by
  rw [contractTrace394]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces394 marked394 darts394
      marks394).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces394 marked394 darts394
      marks394 k,hk⟩

/-- Count the actual neighbours of each of the eight interior vertices. -/
theorem prescribed394 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 22 =>
        graph394.Adj ⟨14 + i.val,by omega⟩ v)).card) = [6, 5, 6, 6, 8, 6, 6, 5] := by
  decide +kernel

theorem interior394 : ∀ i : Fin 8,
    (⟨14 + i.val,by omega⟩ : Fin 22) ∉ boundary394 := by decide +kernel


def marked413 (x y : Fin 20) : Prop :=
  (x=15 ∧ y=16) ∨ (x=16 ∧ y=15)
instance (x y) : Decidable (marked413 x y) := by unfold marked413; infer_instance

theorem marks413 : ∀ d : Fin 90,
    marked413 (vertex413 d) (vertex413 (table413.map.edge d)) ↔
      d ∈ table413.map.insertE darts413 := by decide +kernel

theorem source413 (et : List Color) :
    (cfmap selected413).map.CcRingTrace (cfcontract selected413)
      (cfring selected413).reverse et ↔
      ContractTrace graph413 marked413 boundary413.reverse et := by
  rw [contractTrace413]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces413 marked413 darts413
      marks413).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces413 marked413 darts413
      marks413 k,hk⟩

/-- Count the actual neighbours of each of the eight interior vertices. -/
theorem prescribed413 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 20 =>
        graph413.Adj ⟨12 + i.val,by omega⟩ v)).card) = [7, 5, 6, 5, 8, 5, 5, 5] := by
  decide +kernel

theorem interior413 : ∀ i : Fin 8,
    (⟨12 + i.val,by omega⟩ : Fin 20) ∉ boundary413 := by decide +kernel


def marked420 (x y : Fin 20) : Prop :=
  (x=0 ∧ y=17) ∨ (x=17 ∧ y=0) ∨
  (x=2 ∧ y=17) ∨ (x=17 ∧ y=2) ∨
  (x=12 ∧ y=15) ∨ (x=15 ∧ y=12) ∨
  (x=16 ∧ y=17) ∨ (x=17 ∧ y=16)
instance (x y) : Decidable (marked420 x y) := by unfold marked420; infer_instance

theorem marks420 : ∀ d : Fin 90,
    marked420 (vertex420 d) (vertex420 (table420.map.edge d)) ↔
      d ∈ table420.map.insertE darts420 := by decide +kernel

theorem source420 (et : List Color) :
    (cfmap selected420).map.CcRingTrace (cfcontract selected420)
      (cfring selected420).reverse et ↔
      ContractTrace graph420 marked420 boundary420.reverse et := by
  rw [contractTrace420]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces420 marked420 darts420
      marks420).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces420 marked420 darts420
      marks420 k,hk⟩

/-- Count the actual neighbours of each of the eight interior vertices. -/
theorem prescribed420 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 20 =>
        graph420.Adj ⟨12 + i.val,by omega⟩ v)).card) = [7, 5, 5, 5, 8, 6, 5, 5] := by
  decide +kernel

theorem interior420 : ∀ i : Fin 8,
    (⟨12 + i.val,by omega⟩ : Fin 20) ∉ boundary420 := by decide +kernel


def marked447 (x y : Fin 21) : Prop :=
  (x=0 ∧ y=18) ∨ (x=18 ∧ y=0) ∨
  (x=2 ∧ y=18) ∨ (x=18 ∧ y=2) ∨
  (x=13 ∧ y=16) ∨ (x=16 ∧ y=13) ∨
  (x=17 ∧ y=18) ∨ (x=18 ∧ y=17)
instance (x y) : Decidable (marked447 x y) := by unfold marked447; infer_instance

theorem marks447 : ∀ d : Fin 94,
    marked447 (vertex447 d) (vertex447 (table447.map.edge d)) ↔
      d ∈ table447.map.insertE darts447 := by decide +kernel

theorem source447 (et : List Color) :
    (cfmap selected447).map.CcRingTrace (cfcontract selected447)
      (cfring selected447).reverse et ↔
      ContractTrace graph447 marked447 boundary447.reverse et := by
  rw [contractTrace447]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces447 marked447 darts447
      marks447).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces447 marked447 darts447
      marks447 k,hk⟩

/-- Count the actual neighbours of each of the eight interior vertices. -/
theorem prescribed447 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 21 =>
        graph447.Adj ⟨13 + i.val,by omega⟩ v)).card) = [7, 5, 6, 5, 8, 6, 5, 5] := by
  decide +kernel

theorem interior447 : ∀ i : Fin 8,
    (⟨13 + i.val,by omega⟩ : Fin 21) ∉ boundary447 := by decide +kernel


def marked556 (x y : Fin 20) : Prop :=
  (x=12 ∧ y=17) ∨ (x=17 ∧ y=12)
instance (x y) : Decidable (marked556 x y) := by unfold marked556; infer_instance

theorem marks556 : ∀ d : Fin 90,
    marked556 (vertex556 d) (vertex556 (table556.map.edge d)) ↔
      d ∈ table556.map.insertE darts556 := by decide +kernel

theorem source556 (et : List Color) :
    (cfmap selected556).map.CcRingTrace (cfcontract selected556)
      (cfring selected556).reverse et ↔
      ContractTrace graph556 marked556 boundary556.reverse et := by
  rw [contractTrace556]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces556 marked556 darts556
      marks556).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces556 marked556 darts556
      marks556 k,hk⟩

/-- Count the actual neighbours of each of the eight interior vertices. -/
theorem prescribed556 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 20 =>
        graph556.Adj ⟨12 + i.val,by omega⟩ v)).card) = [8, 5, 5, 5, 8, 5, 5, 5] := by
  decide +kernel

theorem interior556 : ∀ i : Fin 8,
    (⟨12 + i.val,by omega⟩ : Fin 20) ∉ boundary556 := by decide +kernel


def marked558 (x y : Fin 21) : Prop :=
  (x=13 ∧ y=18) ∨ (x=18 ∧ y=13)
instance (x y) : Decidable (marked558 x y) := by unfold marked558; infer_instance

theorem marks558 : ∀ d : Fin 94,
    marked558 (vertex558 d) (vertex558 (table558.map.edge d)) ↔
      d ∈ table558.map.insertE darts558 := by decide +kernel

theorem source558 (et : List Color) :
    (cfmap selected558).map.CcRingTrace (cfcontract selected558)
      (cfring selected558).reverse et ↔
      ContractTrace graph558 marked558 boundary558.reverse et := by
  rw [contractTrace558]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces558 marked558 darts558
      marks558).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces558 marked558 darts558
      marks558 k,hk⟩

/-- Count the actual neighbours of each of the eight interior vertices. -/
theorem prescribed558 :
    (List.finRange 8).map (fun i =>
      (Finset.univ.filter (fun v : Fin 21 =>
        graph558.Adj ⟨13 + i.val,by omega⟩ v)).card) = [8, 5, 5, 5, 8, 5, 6, 5] := by
  decide +kernel

theorem interior558 : ∀ i : Fin 8,
    (⟨13 + i.val,by omega⟩ : Fin 21) ∉ boundary558 := by decide +kernel


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def relabel101_394 : Fin 22 ≃ Fin 22 where
  toFun := ConfigurationTable.lookup "ABCDEFGIJKLMNOPQRSTUVH"
  invFun := ConfigurationTable.lookup "ABCDEFGVHIJKLMNOPQRSTU"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion101_394 : (subdivide graph101 7 6 17) ≃g graph394 where
  toEquiv := (finSuccEquiv' (21 : Fin 22)).symm.trans relabel101_394
  map_rel_iff' := by decide +kernel

theorem triangle101_394 :
    (12 : Fin 94) ∈ ring101 ∧ table101.map.edge 12 = 13 ∧
      IsCyclicChain (fun x y => y = table101.map.node x) [13, 21, 14] ∧
      [13, 21, 14].map vertex101 = [6, 17, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks101_394 : ∀ x y : Option (Fin 21),
    lifted marked101 x y ↔ marked394 (insertion101_394 x) (insertion101_394 y) := by
  decide +kernel

def tail101_394 : List (Fin 21) := [5, 4, 3, 2, 1, 0, 12, 11, 10, 9, 8]

theorem lower101_394 : boundary101.reverse.rotate 12 =
    7 :: 6 :: tail101_394 := by decide +kernel

theorem upper101_394 :
    ((BoundaryTriangleRepair.ports (7 : Fin 21) 6 tail101_394).map
      insertion101_394).rotate 0 = boundary394.reverse := by
  decide +kernel

theorem descend101_394
    (repair : RepairsContract graph394 marked394 boundary394.reverse) :
    RepairsContract graph101 marked101 boundary101.reverse := by
  apply rotate_back _ _ _ 12
  rw [lower101_394]
  apply descent graph101 marked101 7 6 17 tail101_394
    (by decide +kernel) (by decide +kernel)
  exact transport insertion101_394
    (lifted marked101) marked394 marks101_394
    _ _ 0 upper101_394 repair


def relabel362_377 : Fin 21 ≃ Fin 21 where
  toFun := ConfigurationTable.lookup "ABCDEFGHIJLMNOPQRSTUK"
  invFun := ConfigurationTable.lookup "ABCDEFGHIJUKLMNOPQRST"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion362_377 : (subdivide graph362 10 9 14) ≃g graph377 where
  toEquiv := (finSuccEquiv' (20 : Fin 21)).symm.trans relabel362_377
  map_rel_iff' := by decide +kernel

theorem triangle362_377 :
    (48 : Fin 90) ∈ ring362 ∧ table362.map.edge 48 = 49 ∧
      IsCyclicChain (fun x y => y = table362.map.node x) [49, 57, 50] ∧
      [49, 57, 50].map vertex362 = [9, 14, 10] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks362_377 : ∀ x y : Option (Fin 20),
    lifted marked362 x y ↔ marked377 (insertion362_377 x) (insertion362_377 y) := by
  decide +kernel

def tail362_377 : List (Fin 20) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 11]

theorem lower362_377 : boundary362.reverse.rotate 9 =
    10 :: 9 :: tail362_377 := by decide +kernel

theorem upper362_377 :
    ((BoundaryTriangleRepair.ports (10 : Fin 20) 9 tail362_377).map
      insertion362_377).rotate 4 = boundary377.reverse := by
  decide +kernel

theorem descend362_377
    (repair : RepairsContract graph377 marked377 boundary377.reverse) :
    RepairsContract graph362 marked362 boundary362.reverse := by
  apply rotate_back _ _ _ 9
  rw [lower362_377]
  apply descent graph362 marked362 10 9 14 tail362_377
    (by decide +kernel) (by decide +kernel)
  exact transport insertion362_377
    (lifted marked362) marked377 marks362_377
    _ _ 4 upper362_377 repair


def relabel377_394 : Fin 22 ≃ Fin 22 where
  toFun := ConfigurationTable.lookup "ABCEFGHIJKLMNOPQRSTUVD"
  invFun := ConfigurationTable.lookup "ABCVDEFGHIJKLMNOPQRSTU"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion377_394 : (subdivide graph377 3 2 19) ≃g graph394 where
  toEquiv := (finSuccEquiv' (21 : Fin 22)).symm.trans relabel377_394
  map_rel_iff' := by decide +kernel

theorem triangle377_394 :
    (32 : Fin 94) ∈ ring377 ∧ table377.map.edge 32 = 33 ∧
      IsCyclicChain (fun x y => y = table377.map.node x) [33, 41, 34] ∧
      [33, 41, 34].map vertex377 = [2, 19, 3] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks377_394 : ∀ x y : Option (Fin 21),
    lifted marked377 x y ↔ marked394 (insertion377_394 x) (insertion377_394 y) := by
  decide +kernel

def tail377_394 : List (Fin 21) := [1, 0, 12, 11, 10, 9, 8, 7, 6, 5, 4]

theorem lower377_394 : boundary377.reverse.rotate 4 =
    3 :: 2 :: tail377_394 := by decide +kernel

theorem upper377_394 :
    ((BoundaryTriangleRepair.ports (3 : Fin 21) 2 tail377_394).map
      insertion377_394).rotate 10 = boundary394.reverse := by
  decide +kernel

theorem descend377_394
    (repair : RepairsContract graph394 marked394 boundary394.reverse) :
    RepairsContract graph377 marked377 boundary377.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower377_394]
  apply descent graph377 marked377 3 2 19 tail377_394
    (by decide +kernel) (by decide +kernel)
  exact transport insertion377_394
    (lifted marked377) marked394 marks377_394
    _ _ 10 upper377_394 repair


def relabel413_558 : Fin 21 ≃ Fin 21 where
  toFun := ConfigurationTable.lookup "HIJKLMABCDEFRUTSNQPOG"
  invFun := ConfigurationTable.lookup "GHIJKLUABCDEFQTSRMPON"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion413_558 : (subdivide graph413 11 0 12) ≃g graph558 where
  toEquiv := (finSuccEquiv' (20 : Fin 21)).symm.trans relabel413_558
  map_rel_iff' := by decide +kernel

theorem triangle413_558 :
    (39 : Fin 90) ∈ ring413 ∧ table413.map.edge 39 = 38 ∧
      IsCyclicChain (fun x y => y = table413.map.node x) [38, 37, 40] ∧
      [38, 37, 40].map vertex413 = [0, 12, 11] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks413_558 : ∀ x y : Option (Fin 20),
    lifted marked413 x y ↔ marked558 (insertion413_558 x) (insertion413_558 y) := by
  decide +kernel

def tail413_558 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

theorem lower413_558 : boundary413.reverse.rotate 7 =
    11 :: 0 :: tail413_558 := by decide +kernel

theorem upper413_558 :
    ((BoundaryTriangleRepair.ports (11 : Fin 20) 0 tail413_558).map
      insertion413_558).reverse.rotate 4 = boundary558.reverse := by
  decide +kernel

theorem descend413_558
    (repair : RepairsContract graph558 marked558 boundary558.reverse) :
    RepairsContract graph413 marked413 boundary413.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower413_558]
  apply descent graph413 marked413 11 0 12 tail413_558
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion413_558
    (lifted marked413) marked558 marks413_558
    _ _ 4 upper413_558 repair


def relabel420_447 : Fin 21 ≃ Fin 21 where
  toFun := ConfigurationTable.lookup "ABCDEFGHIKLMNOPQRSTUJ"
  invFun := ConfigurationTable.lookup "ABCDEFGHIUJKLMNOPQRST"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion420_447 : (subdivide graph420 9 8 14) ≃g graph447 where
  toEquiv := (finSuccEquiv' (20 : Fin 21)).symm.trans relabel420_447
  map_rel_iff' := by decide +kernel

theorem triangle420_447 :
    (54 : Fin 90) ∈ ring420 ∧ table420.map.edge 54 = 55 ∧
      IsCyclicChain (fun x y => y = table420.map.node x) [55, 63, 56] ∧
      [55, 63, 56].map vertex420 = [8, 14, 9] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks420_447 : ∀ x y : Option (Fin 20),
    lifted marked420 x y ↔ marked447 (insertion420_447 x) (insertion420_447 y) := by
  decide +kernel

def tail420_447 : List (Fin 20) := [7, 6, 5, 4, 3, 2, 1, 0, 11, 10]

theorem lower420_447 : boundary420.reverse.rotate 10 =
    9 :: 8 :: tail420_447 := by decide +kernel

theorem upper420_447 :
    ((BoundaryTriangleRepair.ports (9 : Fin 20) 8 tail420_447).map
      insertion420_447).rotate 3 = boundary447.reverse := by
  decide +kernel

theorem descend420_447
    (repair : RepairsContract graph447 marked447 boundary447.reverse) :
    RepairsContract graph420 marked420 boundary420.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower420_447]
  apply descent graph420 marked420 9 8 14 tail420_447
    (by decide +kernel) (by decide +kernel)
  exact transport insertion420_447
    (lifted marked420) marked447 marks420_447
    _ _ 3 upper420_447 repair


def relabel556_558 : Fin 21 ≃ Fin 21 where
  toFun := ConfigurationTable.lookup "ABDEFGHIJKLMNOPQRSTUC"
  invFun := ConfigurationTable.lookup "ABUCDEFGHIJKLMNOPQRST"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion556_558 : (subdivide graph556 2 1 18) ≃g graph558 where
  toEquiv := (finSuccEquiv' (20 : Fin 21)).symm.trans relabel556_558
  map_rel_iff' := by decide +kernel

theorem triangle556_558 :
    (22 : Fin 90) ∈ ring556 ∧ table556.map.edge 22 = 23 ∧
      IsCyclicChain (fun x y => y = table556.map.node x) [23, 33, 24] ∧
      [23, 33, 24].map vertex556 = [1, 18, 2] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks556_558 : ∀ x y : Option (Fin 20),
    lifted marked556 x y ↔ marked558 (insertion556_558 x) (insertion556_558 y) := by
  decide +kernel

def tail556_558 : List (Fin 20) := [0, 11, 10, 9, 8, 7, 6, 5, 4, 3]

theorem lower556_558 : boundary556.reverse.rotate 4 =
    2 :: 1 :: tail556_558 := by decide +kernel

theorem upper556_558 :
    ((BoundaryTriangleRepair.ports (2 : Fin 20) 1 tail556_558).map
      insertion556_558).rotate 3 = boundary558.reverse := by
  decide +kernel

theorem descend556_558
    (repair : RepairsContract graph558 marked558 boundary558.reverse) :
    RepairsContract graph556 marked556 boundary556.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower556_558]
  apply descent graph556 marked556 2 1 18 tail556_558
    (by decide +kernel) (by decide +kernel)
  exact transport insertion556_558
    (lifted marked556) marked558 marks556_558
    _ _ 3 upper556_558 repair


theorem base394 : CfReducible selected394 := by
  change CfReducible cf394
  exact Bulk.Hyb393.reducible 393 (by decide) (by decide)

theorem repair394 : RepairsContract graph394 marked394 boundary394.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base394.coclosure et ((source394 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace394 es).mp hs,ho⟩


theorem base447 : CfReducible selected447 := by
  change CfReducible cf447
  exact Bulk.Cfg446.reducible 446 (by decide) (by decide)

theorem repair447 : RepairsContract graph447 marked447 boundary447.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base447.coclosure et ((source447 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace447 es).mp hs,ho⟩


theorem base558 : CfReducible selected558 := by
  change CfReducible cf558
  exact Bulk.Cfg557.reducible 557 (by decide) (by decide)

theorem repair558 : RepairsContract graph558 marked558 boundary558.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base558.coclosure et ((source558 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace558 es).mp hs,ho⟩


theorem repair101 : RepairsContract graph101 marked101 boundary101.reverse :=
  descend101_394 repair394

theorem reducible101 : CfReducible selected101 := by
  refine ⟨valid101,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair101 et ((source101 et).mp ht) outside closed start
  exact ⟨es,(ringTrace101 es).mpr hs,ho⟩


theorem repair377 : RepairsContract graph377 marked377 boundary377.reverse :=
  descend377_394 repair394

theorem reducible377 : CfReducible selected377 := by
  refine ⟨valid377,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair377 et ((source377 et).mp ht) outside closed start
  exact ⟨es,(ringTrace377 es).mpr hs,ho⟩


theorem repair413 : RepairsContract graph413 marked413 boundary413.reverse :=
  descend413_558 repair558

theorem reducible413 : CfReducible selected413 := by
  refine ⟨valid413,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair413 et ((source413 et).mp ht) outside closed start
  exact ⟨es,(ringTrace413 es).mpr hs,ho⟩


theorem repair420 : RepairsContract graph420 marked420 boundary420.reverse :=
  descend420_447 repair447

theorem reducible420 : CfReducible selected420 := by
  refine ⟨valid420,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair420 et ((source420 et).mp ht) outside closed start
  exact ⟨es,(ringTrace420 es).mpr hs,ho⟩


theorem repair556 : RepairsContract graph556 marked556 boundary556.reverse :=
  descend556_558 repair558

theorem reducible556 : CfReducible selected556 := by
  refine ⟨valid556,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair556 et ((source556 et).mp ht) outside closed start
  exact ⟨es,(ringTrace556 es).mpr hs,ho⟩


theorem repair362 : RepairsContract graph362 marked362 boundary362.reverse :=
  descend362_377 repair377

theorem reducible362 : CfReducible selected362 := by
  refine ⟨valid362,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair362 et ((source362 et).mp ht) outside closed start
  exact ⟨es,(ringTrace362 es).mpr hs,ho⟩


/-- Reject precisely the attempted inheritance, not R360's own reducer. -/
theorem rejectedDecoder360 : (contractCtree selected360).isSome = false := by
  decide +kernel

theorem rejectedSource360 : ¬ Nonempty (Assignment graph360 marked360) := by
  rintro ⟨k⟩
  have h0 : k.val 0 = k.val 17 := (k.property 0 17 (by decide +kernel)).mpr (by decide)
  have h1 : k.val 1 = k.val 17 := (k.property 1 17 (by decide +kernel)).mpr (by decide)
  have bad : marked360 0 1 := (k.property 0 1 (by decide +kernel)).mp (h0.trans h1.symm)
  exact (by decide : ¬ marked360 0 1) bad

theorem rejectedNativeSource360 (et : List Color) :
    ¬ (cfmap selected360).map.CcRingTrace (cfcontract selected360)
      (cfring selected360).reverse et := by
  intro h
  obtain ⟨k,_⟩ := (source360 et).mp h
  exact rejectedSource360 ⟨k⟩

end FourColor.R101DegreeRepair
