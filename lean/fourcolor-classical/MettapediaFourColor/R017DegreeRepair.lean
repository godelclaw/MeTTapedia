import MettapediaFourColor.R017DegreeInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Hyb073
import FourColor.Bulk.Cfg.Grp12_02
import FourColor.Bulk.Cfg.Hyb140

/-!
# Prescribed-degree sharing on the R017 embedded core

Nine members use the existing boundary-triangle law. The R113 repair
consumes R119 with the contract transported from R141, preserving a single
complete assignment and exterior through both operations. It does not use
R119's independent original repair.

R055 retains its original certificate. The attempted R140 inheritance
identifies the ends of an uncontracted boundary edge; its native decoder
rejects the contract and its complete assignment type is empty.
-/

namespace FourColor.R017DegreeRepair

open Color R017DegreeInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked017 (x y : Fin 18) : Prop :=
  (x=14 ∧ y=16) ∨ (x=16 ∧ y=14)
instance (x y) : Decidable (marked017 x y) := by unfold marked017; infer_instance

theorem marks017 : ∀ d : Fin 80,
    marked017 (vertex017 d) (vertex017 (table017.map.edge d)) ↔
      d ∈ table017.map.insertE darts017 := by decide +kernel

theorem source017 (et : List Color) :
    (cfmap selected017).map.CcRingTrace (cfcontract selected017)
      (cfring selected017).reverse et ↔
      ContractTrace graph017 marked017 boundary017.reverse et := by
  rw [contractTrace017]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces017 marked017 darts017
      marks017).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces017 marked017 darts017
      marks017 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed017 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 18 =>
        graph017.Adj ⟨11 + i.val,by omega⟩ v)).card) = [6, 5, 6, 6, 6, 6, 5] := by
  decide +kernel

theorem interior017 : ∀ i : Fin 7,
    (⟨11 + i.val,by omega⟩ : Fin 18) ∉ boundary017 := by decide +kernel


def marked053 (x y : Fin 18) : Prop :=
  (x=14 ∧ y=16) ∨ (x=16 ∧ y=14)
instance (x y) : Decidable (marked053 x y) := by unfold marked053; infer_instance

theorem marks053 : ∀ d : Fin 80,
    marked053 (vertex053 d) (vertex053 (table053.map.edge d)) ↔
      d ∈ table053.map.insertE darts053 := by decide +kernel

theorem source053 (et : List Color) :
    (cfmap selected053).map.CcRingTrace (cfcontract selected053)
      (cfring selected053).reverse et ↔
      ContractTrace graph053 marked053 boundary053.reverse et := by
  rw [contractTrace053]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces053 marked053 darts053
      marks053).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces053 marked053 darts053
      marks053 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed053 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 18 =>
        graph053.Adj ⟨11 + i.val,by omega⟩ v)).card) = [6, 5, 6, 6, 7, 5, 5] := by
  decide +kernel

theorem interior053 : ∀ i : Fin 7,
    (⟨11 + i.val,by omega⟩ : Fin 18) ∉ boundary053 := by decide +kernel


def marked055 (x y : Fin 18) : Prop :=
  (x=6 ∧ y=14) ∨ (x=14 ∧ y=6) ∨
  (x=7 ∧ y=14) ∨ (x=14 ∧ y=7) ∨
  (x=14 ∧ y=15) ∨ (x=15 ∧ y=14)
instance (x y) : Decidable (marked055 x y) := by unfold marked055; infer_instance

theorem marks055 : ∀ d : Fin 80,
    marked055 (vertex055 d) (vertex055 (table055.map.edge d)) ↔
      d ∈ table055.map.insertE darts055 := by decide +kernel

theorem source055 (et : List Color) :
    (cfmap selected055).map.CcRingTrace (cfcontract selected055)
      (cfring selected055).reverse et ↔
      ContractTrace graph055 marked055 boundary055.reverse et := by
  rw [contractTrace055]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces055 marked055 darts055
      marks055).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces055 marked055 darts055
      marks055 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed055 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 18 =>
        graph055.Adj ⟨11 + i.val,by omega⟩ v)).card) = [5, 5, 6, 6, 7, 6, 5] := by
  decide +kernel

theorem interior055 : ∀ i : Fin 7,
    (⟨11 + i.val,by omega⟩ : Fin 18) ∉ boundary055 := by decide +kernel


def marked056 (x y : Fin 18) : Prop :=
  (x=14 ∧ y=16) ∨ (x=16 ∧ y=14)
instance (x y) : Decidable (marked056 x y) := by unfold marked056; infer_instance

theorem marks056 : ∀ d : Fin 80,
    marked056 (vertex056 d) (vertex056 (table056.map.edge d)) ↔
      d ∈ table056.map.insertE darts056 := by decide +kernel

theorem source056 (et : List Color) :
    (cfmap selected056).map.CcRingTrace (cfcontract selected056)
      (cfring selected056).reverse et ↔
      ContractTrace graph056 marked056 boundary056.reverse et := by
  rw [contractTrace056]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces056 marked056 darts056
      marks056).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces056 marked056 darts056
      marks056 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed056 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 18 =>
        graph056.Adj ⟨11 + i.val,by omega⟩ v)).card) = [6, 5, 5, 6, 7, 6, 5] := by
  decide +kernel

theorem interior056 : ∀ i : Fin 7,
    (⟨11 + i.val,by omega⟩ : Fin 18) ∉ boundary056 := by decide +kernel


def marked061 (x y : Fin 18) : Prop :=
  (x=5 ∧ y=14) ∨ (x=14 ∧ y=5) ∨
  (x=7 ∧ y=14) ∨ (x=14 ∧ y=7) ∨
  (x=14 ∧ y=15) ∨ (x=15 ∧ y=14)
instance (x y) : Decidable (marked061 x y) := by unfold marked061; infer_instance

theorem marks061 : ∀ d : Fin 80,
    marked061 (vertex061 d) (vertex061 (table061.map.edge d)) ↔
      d ∈ table061.map.insertE darts061 := by decide +kernel

theorem source061 (et : List Color) :
    (cfmap selected061).map.CcRingTrace (cfcontract selected061)
      (cfring selected061).reverse et ↔
      ContractTrace graph061 marked061 boundary061.reverse et := by
  rw [contractTrace061]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces061 marked061 darts061
      marks061).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces061 marked061 darts061
      marks061 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed061 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 18 =>
        graph061.Adj ⟨11 + i.val,by omega⟩ v)).card) = [5, 5, 6, 7, 6, 6, 5] := by
  decide +kernel

theorem interior061 : ∀ i : Fin 7,
    (⟨11 + i.val,by omega⟩ : Fin 18) ∉ boundary061 := by decide +kernel


def marked074 (x y : Fin 19) : Prop :=
  (x=15 ∧ y=17) ∨ (x=17 ∧ y=15)
instance (x y) : Decidable (marked074 x y) := by unfold marked074; infer_instance

theorem marks074 : ∀ d : Fin 84,
    marked074 (vertex074 d) (vertex074 (table074.map.edge d)) ↔
      d ∈ table074.map.insertE darts074 := by decide +kernel

theorem source074 (et : List Color) :
    (cfmap selected074).map.CcRingTrace (cfcontract selected074)
      (cfring selected074).reverse et ↔
      ContractTrace graph074 marked074 boundary074.reverse et := by
  rw [contractTrace074]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces074 marked074 darts074
      marks074).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces074 marked074 darts074
      marks074 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed074 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 19 =>
        graph074.Adj ⟨12 + i.val,by omega⟩ v)).card) = [6, 5, 6, 6, 7, 6, 5] := by
  decide +kernel

theorem interior074 : ∀ i : Fin 7,
    (⟨12 + i.val,by omega⟩ : Fin 19) ∉ boundary074 := by decide +kernel


def marked113 (x y : Fin 17) : Prop :=
  (x=10 ∧ y=13) ∨ (x=13 ∧ y=10)
instance (x y) : Decidable (marked113 x y) := by unfold marked113; infer_instance

theorem marks113 : ∀ d : Fin 76,
    marked113 (vertex113 d) (vertex113 (table113.map.edge d)) ↔
      d ∈ table113.map.insertE darts113 := by decide +kernel

theorem source113 (et : List Color) :
    (cfmap selected113).map.CcRingTrace (cfcontract selected113)
      (cfring selected113).reverse et ↔
      ContractTrace graph113 marked113 boundary113.reverse et := by
  rw [contractTrace113]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces113 marked113 darts113
      marks113).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces113 marked113 darts113
      marks113 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed113 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 17 =>
        graph113.Adj ⟨10 + i.val,by omega⟩ v)).card) = [7, 5, 5, 5, 7, 5, 5] := by
  decide +kernel

theorem interior113 : ∀ i : Fin 7,
    (⟨10 + i.val,by omega⟩ : Fin 17) ∉ boundary113 := by decide +kernel


def marked118 (x y : Fin 18) : Prop :=
  (x=5 ∧ y=14) ∨ (x=14 ∧ y=5) ∨
  (x=7 ∧ y=14) ∨ (x=14 ∧ y=7) ∨
  (x=14 ∧ y=15) ∨ (x=15 ∧ y=14)
instance (x y) : Decidable (marked118 x y) := by unfold marked118; infer_instance

theorem marks118 : ∀ d : Fin 80,
    marked118 (vertex118 d) (vertex118 (table118.map.edge d)) ↔
      d ∈ table118.map.insertE darts118 := by decide +kernel

theorem source118 (et : List Color) :
    (cfmap selected118).map.CcRingTrace (cfcontract selected118)
      (cfring selected118).reverse et ↔
      ContractTrace graph118 marked118 boundary118.reverse et := by
  rw [contractTrace118]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces118 marked118 darts118
      marks118).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces118 marked118 darts118
      marks118 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed118 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 18 =>
        graph118.Adj ⟨11 + i.val,by omega⟩ v)).card) = [5, 5, 6, 7, 7, 5, 5] := by
  decide +kernel

theorem interior118 : ∀ i : Fin 7,
    (⟨11 + i.val,by omega⟩ : Fin 18) ∉ boundary118 := by decide +kernel


def marked119 (x y : Fin 18) : Prop :=
  (x=11 ∧ y=14) ∨ (x=14 ∧ y=11)
instance (x y) : Decidable (marked119 x y) := by unfold marked119; infer_instance

theorem marks119 : ∀ d : Fin 80,
    marked119 (vertex119 d) (vertex119 (table119.map.edge d)) ↔
      d ∈ table119.map.insertE darts119 := by decide +kernel

theorem source119 (et : List Color) :
    (cfmap selected119).map.CcRingTrace (cfcontract selected119)
      (cfring selected119).reverse et ↔
      ContractTrace graph119 marked119 boundary119.reverse et := by
  rw [contractTrace119]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces119 marked119 darts119
      marks119).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces119 marked119 darts119
      marks119 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed119 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 18 =>
        graph119.Adj ⟨11 + i.val,by omega⟩ v)).card) = [7, 5, 5, 5, 7, 6, 5] := by
  decide +kernel

theorem interior119 : ∀ i : Fin 7,
    (⟨11 + i.val,by omega⟩ : Fin 18) ∉ boundary119 := by decide +kernel


def marked120 (x y : Fin 18) : Prop :=
  (x=5 ∧ y=14) ∨ (x=14 ∧ y=5) ∨
  (x=13 ∧ y=14) ∨ (x=14 ∧ y=13) ∨
  (x=14 ∧ y=15) ∨ (x=15 ∧ y=14)
instance (x y) : Decidable (marked120 x y) := by unfold marked120; infer_instance

theorem marks120 : ∀ d : Fin 80,
    marked120 (vertex120 d) (vertex120 (table120.map.edge d)) ↔
      d ∈ table120.map.insertE darts120 := by decide +kernel

theorem source120 (et : List Color) :
    (cfmap selected120).map.CcRingTrace (cfcontract selected120)
      (cfring selected120).reverse et ↔
      ContractTrace graph120 marked120 boundary120.reverse et := by
  rw [contractTrace120]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces120 marked120 darts120
      marks120).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces120 marked120 darts120
      marks120 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed120 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 18 =>
        graph120.Adj ⟨11 + i.val,by omega⟩ v)).card) = [7, 5, 5, 6, 7, 5, 5] := by
  decide +kernel

theorem interior120 : ∀ i : Fin 7,
    (⟨11 + i.val,by omega⟩ : Fin 18) ∉ boundary120 := by decide +kernel


def marked124 (x y : Fin 18) : Prop :=
  (x=6 ∧ y=14) ∨ (x=14 ∧ y=6) ∨
  (x=8 ∧ y=14) ∨ (x=14 ∧ y=8) ∨
  (x=14 ∧ y=15) ∨ (x=15 ∧ y=14)
instance (x y) : Decidable (marked124 x y) := by unfold marked124; infer_instance

theorem marks124 : ∀ d : Fin 80,
    marked124 (vertex124 d) (vertex124 (table124.map.edge d)) ↔
      d ∈ table124.map.insertE darts124 := by decide +kernel

theorem source124 (et : List Color) :
    (cfmap selected124).map.CcRingTrace (cfcontract selected124)
      (cfring selected124).reverse et ↔
      ContractTrace graph124 marked124 boundary124.reverse et := by
  rw [contractTrace124]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces124 marked124 darts124
      marks124).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces124 marked124 darts124
      marks124 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed124 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 18 =>
        graph124.Adj ⟨11 + i.val,by omega⟩ v)).card) = [5, 5, 5, 7, 7, 6, 5] := by
  decide +kernel

theorem interior124 : ∀ i : Fin 7,
    (⟨11 + i.val,by omega⟩ : Fin 18) ∉ boundary124 := by decide +kernel


def marked138 (x y : Fin 19) : Prop :=
  (x=6 ∧ y=15) ∨ (x=15 ∧ y=6) ∨
  (x=14 ∧ y=15) ∨ (x=15 ∧ y=14) ∨
  (x=15 ∧ y=16) ∨ (x=16 ∧ y=15)
instance (x y) : Decidable (marked138 x y) := by unfold marked138; infer_instance

theorem marks138 : ∀ d : Fin 84,
    marked138 (vertex138 d) (vertex138 (table138.map.edge d)) ↔
      d ∈ table138.map.insertE darts138 := by decide +kernel

theorem source138 (et : List Color) :
    (cfmap selected138).map.CcRingTrace (cfcontract selected138)
      (cfring selected138).reverse et ↔
      ContractTrace graph138 marked138 boundary138.reverse et := by
  rw [contractTrace138]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces138 marked138 darts138
      marks138).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces138 marked138 darts138
      marks138 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed138 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 19 =>
        graph138.Adj ⟨12 + i.val,by omega⟩ v)).card) = [7, 5, 5, 6, 7, 6, 5] := by
  decide +kernel

theorem interior138 : ∀ i : Fin 7,
    (⟨12 + i.val,by omega⟩ : Fin 19) ∉ boundary138 := by decide +kernel


def marked140 (x y : Fin 19) : Prop :=
  (x=6 ∧ y=15) ∨ (x=15 ∧ y=6) ∨
  (x=8 ∧ y=15) ∨ (x=15 ∧ y=8) ∨
  (x=15 ∧ y=16) ∨ (x=16 ∧ y=15)
instance (x y) : Decidable (marked140 x y) := by unfold marked140; infer_instance

theorem marks140 : ∀ d : Fin 84,
    marked140 (vertex140 d) (vertex140 (table140.map.edge d)) ↔
      d ∈ table140.map.insertE darts140 := by decide +kernel

theorem source140 (et : List Color) :
    (cfmap selected140).map.CcRingTrace (cfcontract selected140)
      (cfring selected140).reverse et ↔
      ContractTrace graph140 marked140 boundary140.reverse et := by
  rw [contractTrace140]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces140 marked140 darts140
      marks140).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces140 marked140 darts140
      marks140 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed140 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 19 =>
        graph140.Adj ⟨12 + i.val,by omega⟩ v)).card) = [5, 5, 6, 7, 7, 6, 5] := by
  decide +kernel

theorem interior140 : ∀ i : Fin 7,
    (⟨12 + i.val,by omega⟩ : Fin 19) ∉ boundary140 := by decide +kernel


def marked141 (x y : Fin 19) : Prop :=
  (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked141 x y) := by unfold marked141; infer_instance

theorem marks141 : ∀ d : Fin 84,
    marked141 (vertex141 d) (vertex141 (table141.map.edge d)) ↔
      d ∈ table141.map.insertE darts141 := by decide +kernel

theorem source141 (et : List Color) :
    (cfmap selected141).map.CcRingTrace (cfcontract selected141)
      (cfring selected141).reverse et ↔
      ContractTrace graph141 marked141 boundary141.reverse et := by
  rw [contractTrace141]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces141 marked141 darts141
      marks141).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces141 marked141 darts141
      marks141 k,hk⟩

/-- Count the actual neighbours of each of the seven interior vertices. -/
theorem prescribed141 :
    (List.finRange 7).map (fun i =>
      (Finset.univ.filter (fun v : Fin 19 =>
        graph141.Adj ⟨12 + i.val,by omega⟩ v)).card) = [7, 5, 6, 5, 7, 6, 5] := by
  decide +kernel

theorem interior141 : ∀ i : Fin 7,
    (⟨12 + i.val,by omega⟩ : Fin 19) ∉ boundary141 := by decide +kernel


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def relabel017_074 : Fin 19 ≃ Fin 19 where
  toFun := ConfigurationTable.lookup "ACDEFGHIJKLMNOPQRSB"
  invFun := ConfigurationTable.lookup "ASBCDEFGHIJKLMNOPQR"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion017_074 : (subdivide graph017 0 1 15) ≃g graph074 where
  toEquiv := (finSuccEquiv' (18 : Fin 19)).symm.trans relabel017_074
  map_rel_iff' := by decide +kernel

theorem triangle017_074 :
    (48 : Fin 80) ∈ ring017 ∧ table017.map.edge 48 = 49 ∧
      IsCyclicChain (fun x y => y = table017.map.node x) [49, 57, 50] ∧
      [49, 57, 50].map vertex017 = [1, 15, 0] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks017_074 : ∀ x y : Option (Fin 18),
    lifted marked017 x y ↔ marked074 (insertion017_074 x) (insertion017_074 y) := by
  decide +kernel

def tail017_074 : List (Fin 18) := [2, 3, 4, 5, 6, 7, 8, 9, 10]

theorem lower017_074 : boundary017.reverse.rotate 3 =
    0 :: 1 :: tail017_074 := by decide +kernel

theorem upper017_074 :
    ((BoundaryTriangleRepair.ports (0 : Fin 18) 1 tail017_074).map
      insertion017_074).rotate 0 = boundary074.reverse := by
  decide +kernel

theorem descend017_074
    (repair : RepairsContract graph074 marked074 boundary074.reverse) :
    RepairsContract graph017 marked017 boundary017.reverse := by
  apply rotate_back _ _ _ 3
  rw [lower017_074]
  apply descent graph017 marked017 0 1 15 tail017_074
    (by decide +kernel) (by decide +kernel)
  exact transport insertion017_074
    (lifted marked017) marked074 marks017_074
    _ _ 0 upper017_074 repair


def relabel053_074 : Fin 19 ≃ Fin 19 where
  toFun := ConfigurationTable.lookup "ABCDEGHIJKLMNOPQRSF"
  invFun := ConfigurationTable.lookup "ABCDESFGHIJKLMNOPQR"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion053_074 : (subdivide graph053 4 5 16) ≃g graph074 where
  toEquiv := (finSuccEquiv' (18 : Fin 19)).symm.trans relabel053_074
  map_rel_iff' := by decide +kernel

theorem triangle053_074 :
    (22 : Fin 80) ∈ ring053 ∧ table053.map.edge 22 = 23 ∧
      IsCyclicChain (fun x y => y = table053.map.node x) [23, 33, 24] ∧
      [23, 33, 24].map vertex053 = [5, 16, 4] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks053_074 : ∀ x y : Option (Fin 18),
    lifted marked053 x y ↔ marked074 (insertion053_074 x) (insertion053_074 y) := by
  decide +kernel

def tail053_074 : List (Fin 18) := [6, 7, 8, 9, 10, 0, 1, 2, 3]

theorem lower053_074 : boundary053.reverse.rotate 4 =
    4 :: 5 :: tail053_074 := by decide +kernel

theorem upper053_074 :
    ((BoundaryTriangleRepair.ports (4 : Fin 18) 5 tail053_074).map
      insertion053_074).rotate 8 = boundary074.reverse := by
  decide +kernel

theorem descend053_074
    (repair : RepairsContract graph074 marked074 boundary074.reverse) :
    RepairsContract graph053 marked053 boundary053.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower053_074]
  apply descent graph053 marked053 4 5 16 tail053_074
    (by decide +kernel) (by decide +kernel)
  exact transport insertion053_074
    (lifted marked053) marked074 marks053_074
    _ _ 8 upper053_074 repair


def relabel056_074 : Fin 19 ≃ Fin 19 where
  toFun := ConfigurationTable.lookup "ABCDEFGHJKLMNOPQRSI"
  invFun := ConfigurationTable.lookup "ABCDEFGHSIJKLMNOPQR"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion056_074 : (subdivide graph056 7 8 13) ≃g graph074 where
  toEquiv := (finSuccEquiv' (18 : Fin 19)).symm.trans relabel056_074
  map_rel_iff' := by decide +kernel

theorem triangle056_074 :
    (38 : Fin 80) ∈ ring056 ∧ table056.map.edge 38 = 39 ∧
      IsCyclicChain (fun x y => y = table056.map.node x) [39, 47, 40] ∧
      [39, 47, 40].map vertex056 = [8, 13, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks056_074 : ∀ x y : Option (Fin 18),
    lifted marked056 x y ↔ marked074 (insertion056_074 x) (insertion056_074 y) := by
  decide +kernel

def tail056_074 : List (Fin 18) := [9, 10, 0, 1, 2, 3, 4, 5, 6]

theorem lower056_074 : boundary056.reverse.rotate 7 =
    7 :: 8 :: tail056_074 := by decide +kernel

theorem upper056_074 :
    ((BoundaryTriangleRepair.ports (7 : Fin 18) 8 tail056_074).map
      insertion056_074).rotate 5 = boundary074.reverse := by
  decide +kernel

theorem descend056_074
    (repair : RepairsContract graph074 marked074 boundary074.reverse) :
    RepairsContract graph056 marked056 boundary056.reverse := by
  apply rotate_back _ _ _ 7
  rw [lower056_074]
  apply descent graph056 marked056 7 8 13 tail056_074
    (by decide +kernel) (by decide +kernel)
  exact transport insertion056_074
    (lifted marked056) marked074 marks056_074
    _ _ 5 upper056_074 repair


def relabel061_140 : Fin 19 ≃ Fin 19 where
  toFun := ConfigurationTable.lookup "ACDEFGHIJKLMNOPQRSB"
  invFun := ConfigurationTable.lookup "ASBCDEFGHIJKLMNOPQR"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion061_140 : (subdivide graph061 0 1 15) ≃g graph140 where
  toEquiv := (finSuccEquiv' (18 : Fin 19)).symm.trans relabel061_140
  map_rel_iff' := by decide +kernel

theorem triangle061_140 :
    (51 : Fin 80) ∈ ring061 ∧ table061.map.edge 51 = 50 ∧
      IsCyclicChain (fun x y => y = table061.map.node x) [50, 49, 52] ∧
      [50, 49, 52].map vertex061 = [1, 15, 0] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks061_140 : ∀ x y : Option (Fin 18),
    lifted marked061 x y ↔ marked140 (insertion061_140 x) (insertion061_140 y) := by
  decide +kernel

def tail061_140 : List (Fin 18) := [2, 3, 4, 5, 6, 7, 8, 9, 10]

theorem lower061_140 : boundary061.reverse.rotate 6 =
    0 :: 1 :: tail061_140 := by decide +kernel

theorem upper061_140 :
    ((BoundaryTriangleRepair.ports (0 : Fin 18) 1 tail061_140).map
      insertion061_140).reverse.rotate 9 = boundary140.reverse := by
  decide +kernel

theorem descend061_140
    (repair : RepairsContract graph140 marked140 boundary140.reverse) :
    RepairsContract graph061 marked061 boundary061.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower061_140]
  apply descent graph061 marked061 0 1 15 tail061_140
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion061_140
    (lifted marked061) marked140 marks061_140
    _ _ 9 upper061_140 repair


def relabel113_119 : Fin 18 ≃ Fin 18 where
  toFun := ConfigurationTable.lookup "ABCDEGHIJKLMNOPQRF"
  invFun := ConfigurationTable.lookup "ABCDERFGHIJKLMNOPQ"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion113_119 : (subdivide graph113 4 5 15) ≃g graph119 where
  toEquiv := (finSuccEquiv' (17 : Fin 18)).symm.trans relabel113_119
  map_rel_iff' := by decide +kernel

theorem triangle113_119 :
    (46 : Fin 76) ∈ ring113 ∧ table113.map.edge 46 = 47 ∧
      IsCyclicChain (fun x y => y = table113.map.node x) [47, 57, 48] ∧
      [47, 57, 48].map vertex113 = [5, 15, 4] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks113_119 : ∀ x y : Option (Fin 17),
    lifted marked113 x y ↔ marked119 (insertion113_119 x) (insertion113_119 y) := by
  decide +kernel

def tail113_119 : List (Fin 17) := [6, 7, 8, 9, 0, 1, 2, 3]

theorem lower113_119 : boundary113.reverse.rotate 6 =
    4 :: 5 :: tail113_119 := by decide +kernel

theorem upper113_119 :
    ((BoundaryTriangleRepair.ports (4 : Fin 17) 5 tail113_119).map
      insertion113_119).rotate 5 = boundary119.reverse := by
  decide +kernel

theorem descend113_119
    (repair : RepairsContract graph119 marked119 boundary119.reverse) :
    RepairsContract graph113 marked113 boundary113.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower113_119]
  apply descent graph113 marked113 4 5 15 tail113_119
    (by decide +kernel) (by decide +kernel)
  exact transport insertion113_119
    (lifted marked113) marked119 marks113_119
    _ _ 5 upper113_119 repair


def relabel118_140 : Fin 19 ≃ Fin 19 where
  toFun := ConfigurationTable.lookup "ABCDEGHIJKLMNOPQRSF"
  invFun := ConfigurationTable.lookup "ABCDESFGHIJKLMNOPQR"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion118_140 : (subdivide graph118 4 5 16) ≃g graph140 where
  toEquiv := (finSuccEquiv' (18 : Fin 19)).symm.trans relabel118_140
  map_rel_iff' := by decide +kernel

theorem triangle118_140 :
    (22 : Fin 80) ∈ ring118 ∧ table118.map.edge 22 = 23 ∧
      IsCyclicChain (fun x y => y = table118.map.node x) [23, 31, 24] ∧
      [23, 31, 24].map vertex118 = [5, 16, 4] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks118_140 : ∀ x y : Option (Fin 18),
    lifted marked118 x y ↔ marked140 (insertion118_140 x) (insertion118_140 y) := by
  decide +kernel

def tail118_140 : List (Fin 18) := [6, 7, 8, 9, 10, 0, 1, 2, 3]

theorem lower118_140 : boundary118.reverse.rotate 4 =
    4 :: 5 :: tail118_140 := by decide +kernel

theorem upper118_140 :
    ((BoundaryTriangleRepair.ports (4 : Fin 18) 5 tail118_140).map
      insertion118_140).reverse.rotate 1 = boundary140.reverse := by
  decide +kernel

theorem descend118_140
    (repair : RepairsContract graph140 marked140 boundary140.reverse) :
    RepairsContract graph118 marked118 boundary118.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower118_140]
  apply descent graph118 marked118 4 5 16 tail118_140
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion118_140
    (lifted marked118) marked140 marks118_140
    _ _ 1 upper118_140 repair


def relabel119_141 : Fin 19 ≃ Fin 19 where
  toFun := ConfigurationTable.lookup "ABCDEFGIJKLMNOPQRSH"
  invFun := ConfigurationTable.lookup "ABCDEFGSHIJKLMNOPQR"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion119_141 : (subdivide graph119 6 7 13) ≃g graph141 where
  toEquiv := (finSuccEquiv' (18 : Fin 19)).symm.trans relabel119_141
  map_rel_iff' := by decide +kernel

theorem triangle119_141 :
    (51 : Fin 80) ∈ ring119 ∧ table119.map.edge 51 = 50 ∧
      IsCyclicChain (fun x y => y = table119.map.node x) [50, 49, 56] ∧
      [50, 49, 56].map vertex119 = [7, 13, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks119_141 : ∀ x y : Option (Fin 18),
    lifted marked119 x y ↔ marked141 (insertion119_141 x) (insertion119_141 y) := by
  decide +kernel

def tail119_141 : List (Fin 18) := [8, 9, 10, 0, 1, 2, 3, 4, 5]

theorem lower119_141 : boundary119.reverse.rotate 8 =
    6 :: 7 :: tail119_141 := by decide +kernel

theorem upper119_141 :
    ((BoundaryTriangleRepair.ports (6 : Fin 18) 7 tail119_141).map
      insertion119_141).reverse.rotate 3 = boundary141.reverse := by
  decide +kernel

theorem descend119_141
    (repair : RepairsContract graph141 marked141 boundary141.reverse) :
    RepairsContract graph119 marked119 boundary119.reverse := by
  apply rotate_back _ _ _ 8
  rw [lower119_141]
  apply descent graph119 marked119 6 7 13 tail119_141
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion119_141
    (lifted marked119) marked141 marks119_141
    _ _ 3 upper119_141 repair


def relabel120_138 : Fin 19 ≃ Fin 19 where
  toFun := ConfigurationTable.lookup "ABCDEGHIJKLMNOPQRSF"
  invFun := ConfigurationTable.lookup "ABCDESFGHIJKLMNOPQR"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion120_138 : (subdivide graph120 4 5 16) ≃g graph138 where
  toEquiv := (finSuccEquiv' (18 : Fin 19)).symm.trans relabel120_138
  map_rel_iff' := by decide +kernel

theorem triangle120_138 :
    (49 : Fin 80) ∈ ring120 ∧ table120.map.edge 49 = 48 ∧
      IsCyclicChain (fun x y => y = table120.map.node x) [48, 47, 50] ∧
      [48, 47, 50].map vertex120 = [5, 16, 4] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks120_138 : ∀ x y : Option (Fin 18),
    lifted marked120 x y ↔ marked138 (insertion120_138 x) (insertion120_138 y) := by
  decide +kernel

def tail120_138 : List (Fin 18) := [6, 7, 8, 9, 10, 0, 1, 2, 3]

theorem lower120_138 : boundary120.reverse.rotate 6 =
    4 :: 5 :: tail120_138 := by decide +kernel

theorem upper120_138 :
    ((BoundaryTriangleRepair.ports (4 : Fin 18) 5 tail120_138).map
      insertion120_138).rotate 6 = boundary138.reverse := by
  decide +kernel

theorem descend120_138
    (repair : RepairsContract graph138 marked138 boundary138.reverse) :
    RepairsContract graph120 marked120 boundary120.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower120_138]
  apply descent graph120 marked120 4 5 16 tail120_138
    (by decide +kernel) (by decide +kernel)
  exact transport insertion120_138
    (lifted marked120) marked138 marks120_138
    _ _ 6 upper120_138 repair


def relabel124_140 : Fin 19 ≃ Fin 19 where
  toFun := ConfigurationTable.lookup "ABCDEFGHIKLMNOPQRSJ"
  invFun := ConfigurationTable.lookup "ABCDEFGHISJKLMNOPQR"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion124_140 : (subdivide graph124 9 8 13) ≃g graph140 where
  toEquiv := (finSuccEquiv' (18 : Fin 19)).symm.trans relabel124_140
  map_rel_iff' := by decide +kernel

theorem triangle124_140 :
    (47 : Fin 80) ∈ ring124 ∧ table124.map.edge 47 = 46 ∧
      IsCyclicChain (fun x y => y = table124.map.node x) [46, 45, 48] ∧
      [46, 45, 48].map vertex124 = [8, 13, 9] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks124_140 : ∀ x y : Option (Fin 18),
    lifted marked124 x y ↔ marked140 (insertion124_140 x) (insertion124_140 y) := by
  decide +kernel

def tail124_140 : List (Fin 18) := [7, 6, 5, 4, 3, 2, 1, 0, 10]

theorem lower124_140 : boundary124.reverse.rotate 4 =
    9 :: 8 :: tail124_140 := by decide +kernel

theorem upper124_140 :
    ((BoundaryTriangleRepair.ports (9 : Fin 18) 8 tail124_140).map
      insertion124_140).rotate 8 = boundary140.reverse := by
  decide +kernel

theorem descend124_140
    (repair : RepairsContract graph140 marked140 boundary140.reverse) :
    RepairsContract graph124 marked124 boundary124.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower124_140]
  apply descent graph124 marked124 9 8 13 tail124_140
    (by decide +kernel) (by decide +kernel)
  exact transport insertion124_140
    (lifted marked124) marked140 marks124_140
    _ _ 8 upper124_140 repair


theorem base074 : CfReducible selected074 := by
  change CfReducible cf074
  exact Bulk.Hyb073.reducible 73 (by decide) (by decide)

theorem repair074 : RepairsContract graph074 marked074 boundary074.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base074.coclosure et ((source074 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace074 es).mp hs,ho⟩


theorem base138 : CfReducible selected138 := by
  change CfReducible cf138
  exact Bulk.Cfg137.reducible 137 (by decide) (by decide)

theorem repair138 : RepairsContract graph138 marked138 boundary138.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base138.coclosure et ((source138 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace138 es).mp hs,ho⟩


theorem base140 : CfReducible selected140 := by
  change CfReducible cf140
  exact Bulk.Cfg139.reducible 139 (by decide) (by decide)

theorem repair140 : RepairsContract graph140 marked140 boundary140.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base140.coclosure et ((source140 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace140 es).mp hs,ho⟩


theorem base141 : CfReducible selected141 := by
  change CfReducible cf141
  exact Bulk.Hyb140.reducible 140 (by decide) (by decide)

theorem repair141 : RepairsContract graph141 marked141 boundary141.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base141.coclosure et ((source141 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace141 es).mp hs,ho⟩


theorem repair017 : RepairsContract graph017 marked017 boundary017.reverse :=
  descend017_074 repair074

theorem reducible017 : CfReducible selected017 := by
  refine ⟨valid017,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair017 et ((source017 et).mp ht) outside closed start
  exact ⟨es,(ringTrace017 es).mpr hs,ho⟩


theorem repair053 : RepairsContract graph053 marked053 boundary053.reverse :=
  descend053_074 repair074

theorem reducible053 : CfReducible selected053 := by
  refine ⟨valid053,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair053 et ((source053 et).mp ht) outside closed start
  exact ⟨es,(ringTrace053 es).mpr hs,ho⟩


theorem repair056 : RepairsContract graph056 marked056 boundary056.reverse :=
  descend056_074 repair074

theorem reducible056 : CfReducible selected056 := by
  refine ⟨valid056,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair056 et ((source056 et).mp ht) outside closed start
  exact ⟨es,(ringTrace056 es).mpr hs,ho⟩


theorem repair061 : RepairsContract graph061 marked061 boundary061.reverse :=
  descend061_140 repair140

theorem reducible061 : CfReducible selected061 := by
  refine ⟨valid061,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair061 et ((source061 et).mp ht) outside closed start
  exact ⟨es,(ringTrace061 es).mpr hs,ho⟩


theorem repair119 : RepairsContract graph119 marked119 boundary119.reverse :=
  descend119_141 repair141

theorem reducible119 : CfReducible selected119 := by
  refine ⟨valid119,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair119 et ((source119 et).mp ht) outside closed start
  exact ⟨es,(ringTrace119 es).mpr hs,ho⟩


theorem repair113 : RepairsContract graph113 marked113 boundary113.reverse :=
  descend113_119 repair119

theorem reducible113 : CfReducible selected113 := by
  refine ⟨valid113,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair113 et ((source113 et).mp ht) outside closed start
  exact ⟨es,(ringTrace113 es).mpr hs,ho⟩


theorem repair118 : RepairsContract graph118 marked118 boundary118.reverse :=
  descend118_140 repair140

theorem reducible118 : CfReducible selected118 := by
  refine ⟨valid118,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair118 et ((source118 et).mp ht) outside closed start
  exact ⟨es,(ringTrace118 es).mpr hs,ho⟩


theorem repair120 : RepairsContract graph120 marked120 boundary120.reverse :=
  descend120_138 repair138

theorem reducible120 : CfReducible selected120 := by
  refine ⟨valid120,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair120 et ((source120 et).mp ht) outside closed start
  exact ⟨es,(ringTrace120 es).mpr hs,ho⟩


theorem repair124 : RepairsContract graph124 marked124 boundary124.reverse :=
  descend124_140 repair140

theorem reducible124 : CfReducible selected124 := by
  refine ⟨valid124,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair124 et ((source124 et).mp ht) outside closed start
  exact ⟨es,(ringTrace124 es).mpr hs,ho⟩


/-- Reject precisely the attempted inheritance, not R055's own reducer. -/
theorem rejectedDecoder055 : (contractCtree selected055).isSome = false := by
  decide +kernel

theorem rejectedSource055 : ¬ Nonempty (Assignment graph055 marked055) := by
  rintro ⟨k⟩
  have h6 : k.val 6 = k.val 14 := (k.property 6 14 (by decide +kernel)).mpr (by decide)
  have h7 : k.val 7 = k.val 14 := (k.property 7 14 (by decide +kernel)).mpr (by decide)
  have bad : marked055 6 7 := (k.property 6 7 (by decide +kernel)).mp (h6.trans h7.symm)
  exact (by decide : ¬ marked055 6 7) bad

theorem rejectedNativeSource055 (et : List Color) :
    ¬ (cfmap selected055).map.CcRingTrace (cfcontract selected055)
      (cfring selected055).reverse et := by
  intro h
  obtain ⟨k,_⟩ := (source055 et).mp h
  exact rejectedSource055 ⟨k⟩

end FourColor.R017DegreeRepair
