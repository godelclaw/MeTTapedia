import MettapediaFourColor.TriangleChainFInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Grp13_01
import FourColor.Bulk.Cfg.Grp13_05
import FourColor.Bulk.Cfg.Grp13_09
import FourColor.Bulk.Cfg.Hyb561
import FourColor.Bulk.Cfg.Grp14_23

/-!
# Composable repairs by deleting an unselected boundary triangle

Each lower configuration inherits a retained upper repair through the
same boundary-triangle theorem. Complete contracted assignments and the
joint relation of one common exterior survive the transport. No independent
lower colouring certificate is used.
-/

namespace FourColor.TriangleChainFRepair

open Color TriangleChainFInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision
set_option maxRecDepth 32768


def marked115 (x y : Fin 20) : Prop :=
  (x = 11 ∧ y = 14) ∨ (x = 14 ∧ y = 11)
instance (x y) : Decidable (marked115 x y) := by unfold marked115; infer_instance

theorem marks115 : ∀ d : Fin 92,
    marked115 (vertex115 d) (vertex115 (table115.map.edge d)) ↔
      d ∈ table115.map.insertE darts115 := by decide +kernel

theorem source115 (et : List Color) :
    (cfmap selected115).map.CcRingTrace (cfcontract selected115)
      (cfring selected115).reverse et ↔
      ContractTrace graph115 marked115 boundary115.reverse et := by
  rw [contractTrace115]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces115 marked115 darts115
      marks115).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces115 marked115 darts115
      marks115 k,hk⟩


def marked131 (x y : Fin 21) : Prop :=
  (x = 12 ∧ y = 15) ∨ (x = 15 ∧ y = 12)
instance (x y) : Decidable (marked131 x y) := by unfold marked131; infer_instance

theorem marks131 : ∀ d : Fin 96,
    marked131 (vertex131 d) (vertex131 (table131.map.edge d)) ↔
      d ∈ table131.map.insertE darts131 := by decide +kernel

theorem source131 (et : List Color) :
    (cfmap selected131).map.CcRingTrace (cfcontract selected131)
      (cfring selected131).reverse et ↔
      ContractTrace graph131 marked131 boundary131.reverse et := by
  rw [contractTrace131]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces131 marked131 darts131
      marks131).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces131 marked131 darts131
      marks131 k,hk⟩


def marked160 (x y : Fin 22) : Prop :=
  (x = 13 ∧ y = 16) ∨ (x = 16 ∧ y = 13)
instance (x y) : Decidable (marked160 x y) := by unfold marked160; infer_instance

theorem marks160 : ∀ d : Fin 100,
    marked160 (vertex160 d) (vertex160 (table160.map.edge d)) ↔
      d ∈ table160.map.insertE darts160 := by decide +kernel

theorem source160 (et : List Color) :
    (cfmap selected160).map.CcRingTrace (cfcontract selected160)
      (cfring selected160).reverse et ↔
      ContractTrace graph160 marked160 boundary160.reverse et := by
  rw [contractTrace160]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces160 marked160 darts160
      marks160).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces160 marked160 darts160
      marks160 k,hk⟩


def marked174 (x y : Fin 22) : Prop :=
  (x = 12 ∧ y = 17) ∨ (x = 17 ∧ y = 12)
instance (x y) : Decidable (marked174 x y) := by unfold marked174; infer_instance

theorem marks174 : ∀ d : Fin 102,
    marked174 (vertex174 d) (vertex174 (table174.map.edge d)) ↔
      d ∈ table174.map.insertE darts174 := by decide +kernel

theorem source174 (et : List Color) :
    (cfmap selected174).map.CcRingTrace (cfcontract selected174)
      (cfring selected174).reverse et ↔
      ContractTrace graph174 marked174 boundary174.reverse et := by
  rw [contractTrace174]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces174 marked174 darts174
      marks174).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces174 marked174 darts174
      marks174 k,hk⟩


def marked214 (x y : Fin 23) : Prop :=
  (x = 13 ∧ y = 18) ∨ (x = 18 ∧ y = 13)
instance (x y) : Decidable (marked214 x y) := by unfold marked214; infer_instance

theorem marks214 : ∀ d : Fin 106,
    marked214 (vertex214 d) (vertex214 (table214.map.edge d)) ↔
      d ∈ table214.map.insertE darts214 := by decide +kernel

theorem source214 (et : List Color) :
    (cfmap selected214).map.CcRingTrace (cfcontract selected214)
      (cfring selected214).reverse et ↔
      ContractTrace graph214 marked214 boundary214.reverse et := by
  rw [contractTrace214]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces214 marked214 darts214
      marks214).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces214 marked214 darts214
      marks214 k,hk⟩


def marked383 (x y : Fin 21) : Prop :=
  (x = 12 ∧ y = 18) ∨ (x = 18 ∧ y = 12)
instance (x y) : Decidable (marked383 x y) := by unfold marked383; infer_instance

theorem marks383 : ∀ d : Fin 96,
    marked383 (vertex383 d) (vertex383 (table383.map.edge d)) ↔
      d ∈ table383.map.insertE darts383 := by decide +kernel

theorem source383 (et : List Color) :
    (cfmap selected383).map.CcRingTrace (cfcontract selected383)
      (cfring selected383).reverse et ↔
      ContractTrace graph383 marked383 boundary383.reverse et := by
  rw [contractTrace383]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces383 marked383 darts383
      marks383).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces383 marked383 darts383
      marks383 k,hk⟩


def marked397 (x y : Fin 22) : Prop :=
  (x = 13 ∧ y = 19) ∨ (x = 19 ∧ y = 13)
instance (x y) : Decidable (marked397 x y) := by unfold marked397; infer_instance

theorem marks397 : ∀ d : Fin 100,
    marked397 (vertex397 d) (vertex397 (table397.map.edge d)) ↔
      d ∈ table397.map.insertE darts397 := by decide +kernel

theorem source397 (et : List Color) :
    (cfmap selected397).map.CcRingTrace (cfcontract selected397)
      (cfring selected397).reverse et ↔
      ContractTrace graph397 marked397 boundary397.reverse et := by
  rw [contractTrace397]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces397 marked397 darts397
      marks397).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces397 marked397 darts397
      marks397 k,hk⟩


def marked419 (x y : Fin 20) : Prop :=
  (x = 12 ∧ y = 15) ∨ (x = 15 ∧ y = 12)
instance (x y) : Decidable (marked419 x y) := by unfold marked419; infer_instance

theorem marks419 : ∀ d : Fin 90,
    marked419 (vertex419 d) (vertex419 (table419.map.edge d)) ↔
      d ∈ table419.map.insertE darts419 := by decide +kernel

theorem source419 (et : List Color) :
    (cfmap selected419).map.CcRingTrace (cfcontract selected419)
      (cfring selected419).reverse et ↔
      ContractTrace graph419 marked419 boundary419.reverse et := by
  rw [contractTrace419]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces419 marked419 darts419
      marks419).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces419 marked419 darts419
      marks419 k,hk⟩


def marked559 (x y : Fin 21) : Prop :=
  (x = 13 ∧ y = 16) ∨ (x = 16 ∧ y = 13)
instance (x y) : Decidable (marked559 x y) := by unfold marked559; infer_instance

theorem marks559 : ∀ d : Fin 94,
    marked559 (vertex559 d) (vertex559 (table559.map.edge d)) ↔
      d ∈ table559.map.insertE darts559 := by decide +kernel

theorem source559 (et : List Color) :
    (cfmap selected559).map.CcRingTrace (cfcontract selected559)
      (cfring selected559).reverse et ↔
      ContractTrace graph559 marked559 boundary559.reverse et := by
  rw [contractTrace559]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces559 marked559 darts559
      marks559).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces559 marked559 darts559
      marks559 k,hk⟩


def marked562 (x y : Fin 22) : Prop :=
  (x = 17 ∧ y = 18) ∨ (x = 18 ∧ y = 17)
instance (x y) : Decidable (marked562 x y) := by unfold marked562; infer_instance

theorem marks562 : ∀ d : Fin 98,
    marked562 (vertex562 d) (vertex562 (table562.map.edge d)) ↔
      d ∈ table562.map.insertE darts562 := by decide +kernel

theorem source562 (et : List Color) :
    (cfmap selected562).map.CcRingTrace (cfcontract selected562)
      (cfring selected562).reverse et ↔
      ContractTrace graph562 marked562 boundary562.reverse et := by
  rw [contractTrace562]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces562 marked562 darts562
      marks562).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces562 marked562 darts562
      marks562 k,hk⟩


def marked594 (x y : Fin 22) : Prop :=
  (x = 7 ∧ y = 17) ∨ (x = 17 ∧ y = 7) ∨
  (x = 9 ∧ y = 17) ∨ (x = 17 ∧ y = 9) ∨
  (x = 13 ∧ y = 17) ∨ (x = 17 ∧ y = 13)
instance (x y) : Decidable (marked594 x y) := by unfold marked594; infer_instance

theorem marks594 : ∀ d : Fin 100,
    marked594 (vertex594 d) (vertex594 (table594.map.edge d)) ↔
      d ∈ table594.map.insertE darts594 := by decide +kernel

theorem source594 (et : List Color) :
    (cfmap selected594).map.CcRingTrace (cfcontract selected594)
      (cfring selected594).reverse et ↔
      ContractTrace graph594 marked594 boundary594.reverse et := by
  rw [contractTrace594]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces594 marked594 darts594
      marks594).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces594 marked594 darts594
      marks594 k,hk⟩


def marked597 (x y : Fin 23) : Prop :=
  (x = 8 ∧ y = 18) ∨ (x = 18 ∧ y = 8) ∨
  (x = 10 ∧ y = 18) ∨ (x = 18 ∧ y = 10) ∨
  (x = 14 ∧ y = 18) ∨ (x = 18 ∧ y = 14)
instance (x y) : Decidable (marked597 x y) := by unfold marked597; infer_instance

theorem marks597 : ∀ d : Fin 104,
    marked597 (vertex597 d) (vertex597 (table597.map.edge d)) ↔
      d ∈ table597.map.insertE darts597 := by decide +kernel

theorem source597 (et : List Color) :
    (cfmap selected597).map.CcRingTrace (cfcontract selected597)
      (cfring selected597).reverse et ↔
      ContractTrace graph597 marked597 boundary597.reverse et := by
  rw [contractTrace597]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces597 marked597 darts597
      marks597).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces597 marked597 darts597
      marks597 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def vertices131_160 : Option (Fin 21) ≃ Fin 22 where
  toFun
    | none => 9
    | some i => ConfigurationTable.lookup "ABCDEFGHIKLMNOPQRSTUV" i
  invFun i := if i = 9 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIAJKLMNOPQRSTU" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion131_160 : (subdivide graph131 9 8 16) ≃g graph160 where
  toEquiv := vertices131_160
  map_rel_iff' := by decide +kernel

theorem triangle131_160 :
    (32 : Fin 96) ∈ ring131 ∧ table131.map.edge 32 = 33 ∧
      IsCyclicChain (fun x y => y = table131.map.node x) [33, 64, 34] ∧
      [33, 64, 34].map vertex131 = [8, 16, 9] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks131_160 : ∀ x y : Option (Fin 21),
    lifted marked131 x y ↔ marked160 (insertion131_160 x) (insertion131_160 y) := by
  decide +kernel

def tail131_160 : List (Fin 21) := [7, 6, 5, 4, 3, 2, 1, 0, 11, 10]

theorem lower131_160 : boundary131.reverse.rotate 7 =
    9 :: 8 :: tail131_160 := by decide +kernel

theorem upper131_160 :
    ((BoundaryTriangleRepair.ports (9 : Fin 21) 8 tail131_160).map
      insertion131_160).rotate 6 = boundary160.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend131_160
    (repair : RepairsContract graph160 marked160 boundary160.reverse) :
    RepairsContract graph131 marked131 boundary131.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower131_160]
  apply descent graph131 marked131 9 8 16 tail131_160
    (by decide +kernel) (by decide +kernel)
  exact transport insertion131_160
    (lifted marked131) marked160 marks131_160
    _ _ 6 upper131_160 repair


def vertices115_131 : Option (Fin 20) ≃ Fin 21 where
  toFun
    | none => 3
    | some i => ConfigurationTable.lookup "ABCEFGHIJKLMNOPQRSTU" i
  invFun i := if i = 3 then none else
    some (ConfigurationTable.lookup "ABCADEFGHIJKLMNOPQRST" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion115_131 : (subdivide graph115 3 2 17) ≃g graph131 where
  toEquiv := vertices115_131
  map_rel_iff' := by decide +kernel

theorem triangle115_131 :
    (62 : Fin 92) ∈ ring115 ∧ table115.map.edge 62 = 63 ∧
      IsCyclicChain (fun x y => y = table115.map.node x) [63, 73, 64] ∧
      [63, 73, 64].map vertex115 = [2, 17, 3] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks115_131 : ∀ x y : Option (Fin 20),
    lifted marked115 x y ↔ marked131 (insertion115_131 x) (insertion115_131 y) := by
  decide +kernel

def tail115_131 : List (Fin 20) := [1, 0, 10, 9, 8, 7, 6, 5, 4]

theorem lower115_131 : boundary115.reverse.rotate 2 =
    3 :: 2 :: tail115_131 := by decide +kernel

theorem upper115_131 :
    ((BoundaryTriangleRepair.ports (3 : Fin 20) 2 tail115_131).map
      insertion115_131).rotate 0 = boundary131.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend115_131
    (repair : RepairsContract graph131 marked131 boundary131.reverse) :
    RepairsContract graph115 marked115 boundary115.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower115_131]
  apply descent graph115 marked115 3 2 17 tail115_131
    (by decide +kernel) (by decide +kernel)
  exact transport insertion115_131
    (lifted marked115) marked131 marks115_131
    _ _ 0 upper115_131 repair


def vertices559_562 : Option (Fin 21) ≃ Fin 22 where
  toFun
    | none => 7
    | some i => ConfigurationTable.lookup "MLKJIGFEDCBANSVUROTQP" i
  invFun i := if i = 7 then none else
    some (ConfigurationTable.lookup "LKJIHGFAEDCBAMRUTQNSPO" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion559_562 : (subdivide graph559 4 5 15) ≃g graph562 where
  toEquiv := vertices559_562
  map_rel_iff' := by decide +kernel

theorem triangle559_562 :
    (56 : Fin 94) ∈ ring559 ∧ table559.map.edge 56 = 57 ∧
      IsCyclicChain (fun x y => y = table559.map.node x) [57, 71, 58] ∧
      [57, 71, 58].map vertex559 = [5, 15, 4] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks559_562 : ∀ x y : Option (Fin 21),
    lifted marked559 x y ↔ marked562 (insertion559_562 x) (insertion559_562 y) := by
  decide +kernel

def tail559_562 : List (Fin 21) := [6, 7, 8, 9, 10, 11, 12, 0, 1, 2, 3]

theorem lower559_562 : boundary559.reverse.rotate 4 =
    4 :: 5 :: tail559_562 := by decide +kernel

theorem upper559_562 :
    ((BoundaryTriangleRepair.ports (4 : Fin 21) 5 tail559_562).map
      insertion559_562).reverse.rotate 5 = boundary562.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend559_562
    (repair : RepairsContract graph562 marked562 boundary562.reverse) :
    RepairsContract graph559 marked559 boundary559.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower559_562]
  apply descent graph559 marked559 4 5 15 tail559_562
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion559_562
    (lifted marked559) marked562 marks559_562
    _ _ 5 upper559_562 repair


def vertices419_559 : Option (Fin 20) ≃ Fin 21 where
  toFun
    | none => 10
    | some i => ConfigurationTable.lookup "ABCDEFGHIJLMNOPQRSTU" i
  invFun i := if i = 10 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIJAKLMNOPQRST" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion419_559 : (subdivide graph419 10 9 16) ≃g graph559 where
  toEquiv := vertices419_559
  map_rel_iff' := by decide +kernel

theorem triangle419_559 :
    (47 : Fin 90) ∈ ring419 ∧ table419.map.edge 47 = 46 ∧
      IsCyclicChain (fun x y => y = table419.map.node x) [46, 45, 48] ∧
      [46, 45, 48].map vertex419 = [9, 16, 10] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks419_559 : ∀ x y : Option (Fin 20),
    lifted marked419 x y ↔ marked559 (insertion419_559 x) (insertion419_559 y) := by
  decide +kernel

def tail419_559 : List (Fin 20) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 11]

theorem lower419_559 : boundary419.reverse.rotate 4 =
    10 :: 9 :: tail419_559 := by decide +kernel

theorem upper419_559 :
    ((BoundaryTriangleRepair.ports (10 : Fin 20) 9 tail419_559).map
      insertion419_559).reverse.rotate 1 = boundary559.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend419_559
    (repair : RepairsContract graph559 marked559 boundary559.reverse) :
    RepairsContract graph419 marked419 boundary419.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower419_559]
  apply descent graph419 marked419 10 9 16 tail419_559
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion419_559
    (lifted marked419) marked559 marks419_559
    _ _ 1 upper419_559 repair


def vertices174_214 : Option (Fin 22) ≃ Fin 23 where
  toFun
    | none => 8
    | some i => ConfigurationTable.lookup "ABCDEFGHJKLMNOPQRSTUVW" i
  invFun i := if i = 8 then none else
    some (ConfigurationTable.lookup "ABCDEFGHAIJKLMNOPQRSTUV" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion174_214 : (subdivide graph174 8 7 20) ≃g graph214 where
  toEquiv := vertices174_214
  map_rel_iff' := by decide +kernel

theorem triangle174_214 :
    (54 : Fin 102) ∈ ring174 ∧ table174.map.edge 54 = 55 ∧
      IsCyclicChain (fun x y => y = table174.map.node x) [55, 65, 56] ∧
      [55, 65, 56].map vertex174 = [7, 20, 8] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks174_214 : ∀ x y : Option (Fin 22),
    lifted marked174 x y ↔ marked214 (insertion174_214 x) (insertion174_214 y) := by
  decide +kernel

def tail174_214 : List (Fin 22) := [6, 5, 4, 3, 2, 1, 0, 11, 10, 9]

theorem lower174_214 : boundary174.reverse.rotate 4 =
    8 :: 7 :: tail174_214 := by decide +kernel

theorem upper174_214 :
    ((BoundaryTriangleRepair.ports (8 : Fin 22) 7 tail174_214).map
      insertion174_214).rotate 9 = boundary214.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend174_214
    (repair : RepairsContract graph214 marked214 boundary214.reverse) :
    RepairsContract graph174 marked174 boundary174.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower174_214]
  apply descent graph174 marked174 8 7 20 tail174_214
    (by decide +kernel) (by decide +kernel)
  exact transport insertion174_214
    (lifted marked174) marked214 marks174_214
    _ _ 9 upper174_214 repair


def vertices383_397 : Option (Fin 21) ≃ Fin 22 where
  toFun
    | none => 12
    | some i => ConfigurationTable.lookup "ABCDEFGHIJKLNOPQRSTUV" i
  invFun i := if i = 12 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIJKLAMNOPQRSTU" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion383_397 : (subdivide graph383 11 0 19) ≃g graph397 where
  toEquiv := vertices383_397
  map_rel_iff' := by decide +kernel

theorem triangle383_397 :
    (46 : Fin 96) ∈ ring383 ∧ table383.map.edge 46 = 47 ∧
      IsCyclicChain (fun x y => y = table383.map.node x) [47, 67, 48] ∧
      [47, 67, 48].map vertex383 = [0, 19, 11] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks383_397 : ∀ x y : Option (Fin 21),
    lifted marked383 x y ↔ marked397 (insertion383_397 x) (insertion383_397 y) := by
  decide +kernel

def tail383_397 : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

theorem lower383_397 : boundary383.reverse.rotate 10 =
    11 :: 0 :: tail383_397 := by decide +kernel

theorem upper383_397 :
    ((BoundaryTriangleRepair.ports (11 : Fin 21) 0 tail383_397).map
      insertion383_397).rotate 3 = boundary397.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend383_397
    (repair : RepairsContract graph397 marked397 boundary397.reverse) :
    RepairsContract graph383 marked383 boundary383.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower383_397]
  apply descent graph383 marked383 11 0 19 tail383_397
    (by decide +kernel) (by decide +kernel)
  exact transport insertion383_397
    (lifted marked383) marked397 marks383_397
    _ _ 3 upper383_397 repair


def vertices594_597 : Option (Fin 22) ≃ Fin 23 where
  toFun
    | none => 7
    | some i => ConfigurationTable.lookup "ABCDEFGIJKLMNOPQRSTUVW" i
  invFun i := if i = 7 then none else
    some (ConfigurationTable.lookup "ABCDEFGAHIJKLMNOPQRSTUV" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion594_597 : (subdivide graph594 6 7 16) ≃g graph597 where
  toEquiv := vertices594_597
  map_rel_iff' := by decide +kernel

theorem triangle594_597 :
    (57 : Fin 100) ∈ ring594 ∧ table594.map.edge 57 = 56 ∧
      IsCyclicChain (fun x y => y = table594.map.node x) [56, 55, 58] ∧
      [56, 55, 58].map vertex594 = [7, 16, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks594_597 : ∀ x y : Option (Fin 22),
    lifted marked594 x y ↔ marked597 (insertion594_597 x) (insertion594_597 y) := by
  decide +kernel

def tail594_597 : List (Fin 22) := [8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5]

theorem lower594_597 : boundary594.reverse.rotate 6 =
    6 :: 7 :: tail594_597 := by decide +kernel

theorem upper594_597 :
    ((BoundaryTriangleRepair.ports (6 : Fin 22) 7 tail594_597).map
      insertion594_597).rotate 8 = boundary597.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend594_597
    (repair : RepairsContract graph597 marked597 boundary597.reverse) :
    RepairsContract graph594 marked594 boundary594.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower594_597]
  apply descent graph594 marked594 6 7 16 tail594_597
    (by decide +kernel) (by decide +kernel)
  exact transport insertion594_597
    (lifted marked594) marked597 marks594_597
    _ _ 8 upper594_597 repair


theorem base160 : CfReducible selected160 := by
  change CfReducible cf160
  exact Bulk.Cfg159.reducible 159 (by decide) (by decide)

theorem repair160 : RepairsContract graph160 marked160 boundary160.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base160.coclosure et ((source160 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace160 es).mp hs,ho⟩


theorem base214 : CfReducible selected214 := by
  change CfReducible cf214
  exact Bulk.Cfg213.reducible 213 (by decide) (by decide)

theorem repair214 : RepairsContract graph214 marked214 boundary214.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base214.coclosure et ((source214 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace214 es).mp hs,ho⟩


theorem base397 : CfReducible selected397 := by
  change CfReducible cf397
  exact Bulk.Cfg396.reducible 396 (by decide) (by decide)

theorem repair397 : RepairsContract graph397 marked397 boundary397.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base397.coclosure et ((source397 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace397 es).mp hs,ho⟩


theorem base562 : CfReducible selected562 := by
  change CfReducible cf562
  exact Bulk.Hyb561.reducible 561 (by decide) (by decide)

theorem repair562 : RepairsContract graph562 marked562 boundary562.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base562.coclosure et ((source562 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace562 es).mp hs,ho⟩


theorem base597 : CfReducible selected597 := by
  change CfReducible cf597
  exact Bulk.Cfg596.reducible 596 (by decide) (by decide)

theorem repair597 : RepairsContract graph597 marked597 boundary597.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base597.coclosure et ((source597 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace597 es).mp hs,ho⟩


theorem repair131 : RepairsContract graph131 marked131 boundary131.reverse :=
  descend131_160 repair160

theorem reducible131 : CfReducible selected131 := by
  refine ⟨valid131,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair131 et ((source131 et).mp ht) outside closed start
  exact ⟨es,(ringTrace131 es).mpr hs,ho⟩


theorem repair115 : RepairsContract graph115 marked115 boundary115.reverse :=
  descend115_131 repair131

theorem reducible115 : CfReducible selected115 := by
  refine ⟨valid115,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair115 et ((source115 et).mp ht) outside closed start
  exact ⟨es,(ringTrace115 es).mpr hs,ho⟩


theorem repair559 : RepairsContract graph559 marked559 boundary559.reverse :=
  descend559_562 repair562

theorem reducible559 : CfReducible selected559 := by
  refine ⟨valid559,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair559 et ((source559 et).mp ht) outside closed start
  exact ⟨es,(ringTrace559 es).mpr hs,ho⟩


theorem repair419 : RepairsContract graph419 marked419 boundary419.reverse :=
  descend419_559 repair559

theorem reducible419 : CfReducible selected419 := by
  refine ⟨valid419,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair419 et ((source419 et).mp ht) outside closed start
  exact ⟨es,(ringTrace419 es).mpr hs,ho⟩


theorem repair174 : RepairsContract graph174 marked174 boundary174.reverse :=
  descend174_214 repair214

theorem reducible174 : CfReducible selected174 := by
  refine ⟨valid174,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair174 et ((source174 et).mp ht) outside closed start
  exact ⟨es,(ringTrace174 es).mpr hs,ho⟩


theorem repair383 : RepairsContract graph383 marked383 boundary383.reverse :=
  descend383_397 repair397

theorem reducible383 : CfReducible selected383 := by
  refine ⟨valid383,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair383 et ((source383 et).mp ht) outside closed start
  exact ⟨es,(ringTrace383 es).mpr hs,ho⟩


theorem repair594 : RepairsContract graph594 marked594 boundary594.reverse :=
  descend594_597 repair597

theorem reducible594 : CfReducible selected594 := by
  refine ⟨valid594,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair594 et ((source594 et).mp ht) outside closed start
  exact ⟨es,(ringTrace594 es).mpr hs,ho⟩


end FourColor.TriangleChainFRepair
