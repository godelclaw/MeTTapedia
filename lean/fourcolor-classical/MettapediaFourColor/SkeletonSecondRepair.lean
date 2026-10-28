import MettapediaFourColor.SkeletonSecondInputs
import MettapediaFourColor.ConfigurationContractRepair
import FourColor.Bulk.Cfg.Hyb072
import FourColor.Bulk.Cfg.Grp12_00
import FourColor.Bulk.Cfg.Hyb138
import FourColor.Bulk.Cfg.Hyb143
import FourColor.Bulk.Cfg.Hyb144
import FourColor.Bulk.Cfg.Grp11_01
import FourColor.Bulk.Cfg.Grp12_04
import FourColor.Bulk.Cfg.Grp12_06

/-!
# Shared native contraction repairs inside one skeleton

Each lower member is obtained from a retained reference member by deleting
one actual boundary triangle. Selected edges include all contracted exterior
attachments, not only internal edges. One complete assignment, ordered ring
and common exterior are retained at every descent.

This applies the same graph-operation law; it does not assume numerical
degree monotonicity or classify arbitrary attachments by interior shape.
-/

namespace FourColor.SkeletonSecondRepair

open Color SkeletonSecondInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked052 (x y : Fin 18) : Prop := (x=11 ∧ y=16) ∨ (x=16 ∧ y=11)
instance (x y) : Decidable (marked052 x y) := by unfold marked052; infer_instance

theorem marks052 : ∀ d : Fin 80,
    marked052 (vertex052 d) (vertex052 (table052.map.edge d)) ↔
      d ∈ table052.map.insertE darts052 := by decide +kernel

theorem source052 (et : List Color) :
    (cfmap selected052).map.CcRingTrace (cfcontract selected052)
      (cfring selected052).reverse et ↔
      ContractTrace graph052 marked052 boundary052.reverse et := by
  rw [contractTrace052]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces052 marked052 darts052
      marks052).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces052 marked052 darts052
      marks052 k,hk⟩


def marked054 (x y : Fin 18) : Prop := (x=7 ∧ y=14) ∨ (x=14 ∧ y=7) ∨ (x=11 ∧ y=15) ∨ (x=15 ∧ y=11)
instance (x y) : Decidable (marked054 x y) := by unfold marked054; infer_instance

theorem marks054 : ∀ d : Fin 80,
    marked054 (vertex054 d) (vertex054 (table054.map.edge d)) ↔
      d ∈ table054.map.insertE darts054 := by decide +kernel

theorem source054 (et : List Color) :
    (cfmap selected054).map.CcRingTrace (cfcontract selected054)
      (cfring selected054).reverse et ↔
      ContractTrace graph054 marked054 boundary054.reverse et := by
  rw [contractTrace054]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces054 marked054 darts054
      marks054).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces054 marked054 darts054
      marks054 k,hk⟩


def marked057 (x y : Fin 18) : Prop :=
  (x=4 ∧ y=14) ∨
  (x=14 ∧ y=4) ∨
  (x=6 ∧ y=14) ∨
  (x=14 ∧ y=6) ∨
  (x=11 ∧ y=14) ∨
  (x=14 ∧ y=11)
instance (x y) : Decidable (marked057 x y) := by unfold marked057; infer_instance

theorem marks057 : ∀ d : Fin 80,
    marked057 (vertex057 d) (vertex057 (table057.map.edge d)) ↔
      d ∈ table057.map.insertE darts057 := by decide +kernel

theorem source057 (et : List Color) :
    (cfmap selected057).map.CcRingTrace (cfcontract selected057)
      (cfring selected057).reverse et ↔
      ContractTrace graph057 marked057 boundary057.reverse et := by
  rw [contractTrace057]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces057 marked057 darts057
      marks057).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces057 marked057 darts057
      marks057 k,hk⟩


def marked058 (x y : Fin 18) : Prop := (x=6 ∧ y=14) ∨ (x=14 ∧ y=6) ∨ (x=11 ∧ y=15) ∨ (x=15 ∧ y=11)
instance (x y) : Decidable (marked058 x y) := by unfold marked058; infer_instance

theorem marks058 : ∀ d : Fin 80,
    marked058 (vertex058 d) (vertex058 (table058.map.edge d)) ↔
      d ∈ table058.map.insertE darts058 := by decide +kernel

theorem source058 (et : List Color) :
    (cfmap selected058).map.CcRingTrace (cfcontract selected058)
      (cfring selected058).reverse et ↔
      ContractTrace graph058 marked058 boundary058.reverse et := by
  rw [contractTrace058]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces058 marked058 darts058
      marks058).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces058 marked058 darts058
      marks058 k,hk⟩


def marked073 (x y : Fin 19) : Prop := (x=12 ∧ y=17) ∨ (x=17 ∧ y=12)
instance (x y) : Decidable (marked073 x y) := by unfold marked073; infer_instance

theorem marks073 : ∀ d : Fin 84,
    marked073 (vertex073 d) (vertex073 (table073.map.edge d)) ↔
      d ∈ table073.map.insertE darts073 := by decide +kernel

theorem source073 (et : List Color) :
    (cfmap selected073).map.CcRingTrace (cfcontract selected073)
      (cfring selected073).reverse et ↔
      ContractTrace graph073 marked073 boundary073.reverse et := by
  rw [contractTrace073]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces073 marked073 darts073
      marks073).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces073 marked073 darts073
      marks073 k,hk⟩


def marked075 (x y : Fin 19) : Prop := (x=7 ∧ y=15) ∨ (x=15 ∧ y=7) ∨ (x=12 ∧ y=16) ∨ (x=16 ∧ y=12)
instance (x y) : Decidable (marked075 x y) := by unfold marked075; infer_instance

theorem marks075 : ∀ d : Fin 84,
    marked075 (vertex075 d) (vertex075 (table075.map.edge d)) ↔
      d ∈ table075.map.insertE darts075 := by decide +kernel

theorem source075 (et : List Color) :
    (cfmap selected075).map.CcRingTrace (cfcontract selected075)
      (cfring selected075).reverse et ↔
      ContractTrace graph075 marked075 boundary075.reverse et := by
  rw [contractTrace075]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces075 marked075 darts075
      marks075).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces075 marked075 darts075
      marks075 k,hk⟩


def marked121 (x y : Fin 18) : Prop := (x=14 ∧ y=15) ∨ (x=15 ∧ y=14)
instance (x y) : Decidable (marked121 x y) := by unfold marked121; infer_instance

theorem marks121 : ∀ d : Fin 80,
    marked121 (vertex121 d) (vertex121 (table121.map.edge d)) ↔
      d ∈ table121.map.insertE darts121 := by decide +kernel

theorem source121 (et : List Color) :
    (cfmap selected121).map.CcRingTrace (cfcontract selected121)
      (cfring selected121).reverse et ↔
      ContractTrace graph121 marked121 boundary121.reverse et := by
  rw [contractTrace121]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces121 marked121 darts121
      marks121).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces121 marked121 darts121
      marks121 k,hk⟩


def marked122 (x y : Fin 18) : Prop := (x=11 ∧ y=16) ∨ (x=16 ∧ y=11)
instance (x y) : Decidable (marked122 x y) := by unfold marked122; infer_instance

theorem marks122 : ∀ d : Fin 80,
    marked122 (vertex122 d) (vertex122 (table122.map.edge d)) ↔
      d ∈ table122.map.insertE darts122 := by decide +kernel

theorem source122 (et : List Color) :
    (cfmap selected122).map.CcRingTrace (cfcontract selected122)
      (cfring selected122).reverse et ↔
      ContractTrace graph122 marked122 boundary122.reverse et := by
  rw [contractTrace122]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces122 marked122 darts122
      marks122).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces122 marked122 darts122
      marks122 k,hk⟩


def marked126 (x y : Fin 18) : Prop :=
  (x=0 ∧ y=16) ∨
  (x=16 ∧ y=0) ∨
  (x=5 ∧ y=14) ∨
  (x=14 ∧ y=5) ∨
  (x=11 ∧ y=14) ∨
  (x=14 ∧ y=11) ∨
  (x=15 ∧ y=16) ∨
  (x=16 ∧ y=15)
instance (x y) : Decidable (marked126 x y) := by unfold marked126; infer_instance

theorem marks126 : ∀ d : Fin 80,
    marked126 (vertex126 d) (vertex126 (table126.map.edge d)) ↔
      d ∈ table126.map.insertE darts126 := by decide +kernel

theorem source126 (et : List Color) :
    (cfmap selected126).map.CcRingTrace (cfcontract selected126)
      (cfring selected126).reverse et ↔
      ContractTrace graph126 marked126 boundary126.reverse et := by
  rw [contractTrace126]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces126 marked126 darts126
      marks126).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces126 marked126 darts126
      marks126 k,hk⟩


def marked139 (x y : Fin 19) : Prop := (x=12 ∧ y=17) ∨ (x=17 ∧ y=12)
instance (x y) : Decidable (marked139 x y) := by unfold marked139; infer_instance

theorem marks139 : ∀ d : Fin 84,
    marked139 (vertex139 d) (vertex139 (table139.map.edge d)) ↔
      d ∈ table139.map.insertE darts139 := by decide +kernel

theorem source139 (et : List Color) :
    (cfmap selected139).map.CcRingTrace (cfcontract selected139)
      (cfring selected139).reverse et ↔
      ContractTrace graph139 marked139 boundary139.reverse et := by
  rw [contractTrace139]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces139 marked139 darts139
      marks139).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces139 marked139 darts139
      marks139 k,hk⟩


def marked144 (x y : Fin 19) : Prop := (x=15 ∧ y=16) ∨ (x=16 ∧ y=15)
instance (x y) : Decidable (marked144 x y) := by unfold marked144; infer_instance

theorem marks144 : ∀ d : Fin 84,
    marked144 (vertex144 d) (vertex144 (table144.map.edge d)) ↔
      d ∈ table144.map.insertE darts144 := by decide +kernel

theorem source144 (et : List Color) :
    (cfmap selected144).map.CcRingTrace (cfcontract selected144)
      (cfring selected144).reverse et ↔
      ContractTrace graph144 marked144 boundary144.reverse et := by
  rw [contractTrace144]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces144 marked144 darts144
      marks144).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces144 marked144 darts144
      marks144 k,hk⟩


def marked145 (x y : Fin 19) : Prop :=
  (x=0 ∧ y=17) ∨
  (x=17 ∧ y=0) ∨
  (x=6 ∧ y=15) ∨
  (x=15 ∧ y=6) ∨
  (x=12 ∧ y=15) ∨
  (x=15 ∧ y=12) ∨
  (x=16 ∧ y=17) ∨
  (x=17 ∧ y=16)
instance (x y) : Decidable (marked145 x y) := by unfold marked145; infer_instance

theorem marks145 : ∀ d : Fin 84,
    marked145 (vertex145 d) (vertex145 (table145.map.edge d)) ↔
      d ∈ table145.map.insertE darts145 := by decide +kernel

theorem source145 (et : List Color) :
    (cfmap selected145).map.CcRingTrace (cfcontract selected145)
      (cfring selected145).reverse et ↔
      ContractTrace graph145 marked145 boundary145.reverse et := by
  rw [contractTrace145]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces145 marked145 darts145
      marks145).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces145 marked145 darts145
      marks145 k,hk⟩


def marked329 (x y : Fin 17) : Prop := (x=10 ∧ y=15) ∨ (x=15 ∧ y=10)
instance (x y) : Decidable (marked329 x y) := by unfold marked329; infer_instance

theorem marks329 : ∀ d : Fin 76,
    marked329 (vertex329 d) (vertex329 (table329.map.edge d)) ↔
      d ∈ table329.map.insertE darts329 := by decide +kernel

theorem source329 (et : List Color) :
    (cfmap selected329).map.CcRingTrace (cfcontract selected329)
      (cfring selected329).reverse et ↔
      ContractTrace graph329 marked329 boundary329.reverse et := by
  rw [contractTrace329]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces329 marked329 darts329
      marks329).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces329 marked329 darts329
      marks329 k,hk⟩


def marked336 (x y : Fin 18) : Prop :=
  (x=4 ∧ y=14) ∨
  (x=14 ∧ y=4) ∨
  (x=6 ∧ y=14) ∨
  (x=14 ∧ y=6) ∨
  (x=11 ∧ y=14) ∨
  (x=14 ∧ y=11)
instance (x y) : Decidable (marked336 x y) := by unfold marked336; infer_instance

theorem marks336 : ∀ d : Fin 80,
    marked336 (vertex336 d) (vertex336 (table336.map.edge d)) ↔
      d ∈ table336.map.insertE darts336 := by decide +kernel

theorem source336 (et : List Color) :
    (cfmap selected336).map.CcRingTrace (cfcontract selected336)
      (cfring selected336).reverse et ↔
      ContractTrace graph336 marked336 boundary336.reverse et := by
  rw [contractTrace336]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces336 marked336 darts336
      marks336).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces336 marked336 darts336
      marks336 k,hk⟩


def marked337 (x y : Fin 18) : Prop :=
  (x=4 ∧ y=14) ∨
  (x=14 ∧ y=4) ∨
  (x=6 ∧ y=14) ∨
  (x=14 ∧ y=6) ∨
  (x=11 ∧ y=14) ∨
  (x=14 ∧ y=11)
instance (x y) : Decidable (marked337 x y) := by unfold marked337; infer_instance

theorem marks337 : ∀ d : Fin 80,
    marked337 (vertex337 d) (vertex337 (table337.map.edge d)) ↔
      d ∈ table337.map.insertE darts337 := by decide +kernel

theorem source337 (et : List Color) :
    (cfmap selected337).map.CcRingTrace (cfcontract selected337)
      (cfring selected337).reverse et ↔
      ContractTrace graph337 marked337 boundary337.reverse et := by
  rw [contractTrace337]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces337 marked337 darts337
      marks337).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces337 marked337 darts337
      marks337 k,hk⟩


def marked340 (x y : Fin 18) : Prop := (x=11 ∧ y=16) ∨ (x=16 ∧ y=11)
instance (x y) : Decidable (marked340 x y) := by unfold marked340; infer_instance

theorem marks340 : ∀ d : Fin 80,
    marked340 (vertex340 d) (vertex340 (table340.map.edge d)) ↔
      d ∈ table340.map.insertE darts340 := by decide +kernel

theorem source340 (et : List Color) :
    (cfmap selected340).map.CcRingTrace (cfcontract selected340)
      (cfring selected340).reverse et ↔
      ContractTrace graph340 marked340 boundary340.reverse et := by
  rw [contractTrace340]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces340 marked340 darts340
      marks340).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces340 marked340 darts340
      marks340 k,hk⟩


def marked342 (x y : Fin 18) : Prop :=
  (x=3 ∧ y=14) ∨
  (x=14 ∧ y=3) ∨
  (x=5 ∧ y=14) ∨
  (x=14 ∧ y=5) ∨
  (x=11 ∧ y=14) ∨
  (x=14 ∧ y=11)
instance (x y) : Decidable (marked342 x y) := by unfold marked342; infer_instance

theorem marks342 : ∀ d : Fin 80,
    marked342 (vertex342 d) (vertex342 (table342.map.edge d)) ↔
      d ∈ table342.map.insertE darts342 := by decide +kernel

theorem source342 (et : List Color) :
    (cfmap selected342).map.CcRingTrace (cfcontract selected342)
      (cfring selected342).reverse et ↔
      ContractTrace graph342 marked342 boundary342.reverse et := by
  rw [contractTrace342]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces342 marked342 darts342
      marks342).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces342 marked342 darts342
      marks342 k,hk⟩


def marked357 (x y : Fin 19) : Prop :=
  (x=4 ∧ y=15) ∨
  (x=15 ∧ y=4) ∨
  (x=6 ∧ y=15) ∨
  (x=15 ∧ y=6) ∨
  (x=12 ∧ y=15) ∨
  (x=15 ∧ y=12)
instance (x y) : Decidable (marked357 x y) := by unfold marked357; infer_instance

theorem marks357 : ∀ d : Fin 84,
    marked357 (vertex357 d) (vertex357 (table357.map.edge d)) ↔
      d ∈ table357.map.insertE darts357 := by decide +kernel

theorem source357 (et : List Color) :
    (cfmap selected357).map.CcRingTrace (cfcontract selected357)
      (cfring selected357).reverse et ↔
      ContractTrace graph357 marked357 boundary357.reverse et := by
  rw [contractTrace357]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces357 marked357 darts357
      marks357).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces357 marked357 darts357
      marks357 k,hk⟩


def marked358 (x y : Fin 19) : Prop :=
  (x=4 ∧ y=15) ∨
  (x=15 ∧ y=4) ∨
  (x=6 ∧ y=15) ∨
  (x=15 ∧ y=6) ∨
  (x=12 ∧ y=15) ∨
  (x=15 ∧ y=12)
instance (x y) : Decidable (marked358 x y) := by unfold marked358; infer_instance

theorem marks358 : ∀ d : Fin 84,
    marked358 (vertex358 d) (vertex358 (table358.map.edge d)) ↔
      d ∈ table358.map.insertE darts358 := by decide +kernel

theorem source358 (et : List Color) :
    (cfmap selected358).map.CcRingTrace (cfcontract selected358)
      (cfring selected358).reverse et ↔
      ContractTrace graph358 marked358 boundary358.reverse et := by
  rw [contractTrace358]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces358 marked358 darts358
      marks358).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces358 marked358 darts358
      marks358 k,hk⟩


def marked402 (x y : Fin 18) : Prop :=
  (x=0 ∧ y=11) ∨
  (x=11 ∧ y=0) ∨
  (x=9 ∧ y=11) ∨
  (x=11 ∧ y=9) ∨
  (x=11 ∧ y=15) ∨
  (x=15 ∧ y=11)
instance (x y) : Decidable (marked402 x y) := by unfold marked402; infer_instance

theorem marks402 : ∀ d : Fin 80,
    marked402 (vertex402 d) (vertex402 (table402.map.edge d)) ↔
      d ∈ table402.map.insertE darts402 := by decide +kernel

theorem source402 (et : List Color) :
    (cfmap selected402).map.CcRingTrace (cfcontract selected402)
      (cfring selected402).reverse et ↔
      ContractTrace graph402 marked402 boundary402.reverse et := by
  rw [contractTrace402]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces402 marked402 darts402
      marks402).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces402 marked402 darts402
      marks402 k,hk⟩


def marked410 (x y : Fin 19) : Prop :=
  (x=0 ∧ y=12) ∨
  (x=12 ∧ y=0) ∨
  (x=10 ∧ y=12) ∨
  (x=12 ∧ y=10) ∨
  (x=12 ∧ y=16) ∨
  (x=16 ∧ y=12)
instance (x y) : Decidable (marked410 x y) := by unfold marked410; infer_instance

theorem marks410 : ∀ d : Fin 84,
    marked410 (vertex410 d) (vertex410 (table410.map.edge d)) ↔
      d ∈ table410.map.insertE darts410 := by decide +kernel

theorem source410 (et : List Color) :
    (cfmap selected410).map.CcRingTrace (cfcontract selected410)
      (cfring selected410).reverse et ↔
      ContractTrace graph410 marked410 boundary410.reverse et := by
  rw [contractTrace410]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces410 marked410 darts410
      marks410).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces410 marked410 darts410
      marks410 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def insertion052_073 : (subdivide graph052 8 9 13) ≃g graph073 where
  toEquiv := (finSuccEquiv' (9 : Fin 19)).symm
  map_rel_iff' := by decide +kernel

theorem triangle052_073 :
    (17 : Fin 80) ∈ ring052 ∧ table052.map.edge 17 = 16 ∧
      IsCyclicChain (fun x y => y = table052.map.node x) [16, 15, 18] ∧
      [16, 15, 18].map vertex052 = [9, 13, 8] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks052_073 : ∀ x y : Option (Fin 18),
    lifted marked052 x y ↔ marked073 (insertion052_073 x) (insertion052_073 y) := by
  decide +kernel

def tail052_073 : List (Fin 18) := [10, 0, 1, 2, 3, 4, 5, 6, 7]

theorem lower052_073 : boundary052.reverse.rotate 10 =
    8 :: 9 :: tail052_073 := by decide +kernel

theorem upper052_073 :
    ((BoundaryTriangleRepair.ports (8 : Fin 18) 9 tail052_073).map
      insertion052_073).rotate 2 = boundary073.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend052_073
    (repair : RepairsContract graph073 marked073 boundary073.reverse) :
    RepairsContract graph052 marked052 boundary052.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower052_073]
  apply descent graph052 marked052 8 9 13 tail052_073
    (by decide +kernel) (by decide +kernel)
  exact transport insertion052_073 (lifted marked052) marked073 marks052_073
    _ _ 2 upper052_073 repair


def insertion054_075 : (subdivide graph054 8 7 13) ≃g graph075 where
  toEquiv := (finSuccEquiv' (8 : Fin 19)).symm
  map_rel_iff' := by decide +kernel

theorem triangle054_075 :
    (28 : Fin 80) ∈ ring054 ∧ table054.map.edge 28 = 29 ∧
      IsCyclicChain (fun x y => y = table054.map.node x) [29, 37, 30] ∧
      [29, 37, 30].map vertex054 = [7, 13, 8] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks054_075 : ∀ x y : Option (Fin 18),
    lifted marked054 x y ↔ marked075 (insertion054_075 x) (insertion054_075 y) := by
  decide +kernel

def tail054_075 : List (Fin 18) := [6, 5, 4, 3, 2, 1, 0, 10, 9]

theorem lower054_075 : boundary054.reverse.rotate 2 =
    8 :: 7 :: tail054_075 := by decide +kernel

theorem upper054_075 :
    ((BoundaryTriangleRepair.ports (8 : Fin 18) 7 tail054_075).map
      insertion054_075).rotate 10 = boundary075.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend054_075
    (repair : RepairsContract graph075 marked075 boundary075.reverse) :
    RepairsContract graph054 marked054 boundary054.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower054_075]
  apply descent graph054 marked054 8 7 13 tail054_075
    (by decide +kernel) (by decide +kernel)
  exact transport insertion054_075 (lifted marked054) marked075 marks054_075
    _ _ 10 upper054_075 repair


def insertion057_358 : (subdivide graph057 0 10 11) ≃g graph358 where
  toEquiv := (finSuccEquiv' (11 : Fin 19)).symm
  map_rel_iff' := by decide +kernel

theorem triangle057_358 :
    (12 : Fin 80) ∈ ring057 ∧ table057.map.edge 12 = 13 ∧
      IsCyclicChain (fun x y => y = table057.map.node x) [13, 21, 14] ∧
      [13, 21, 14].map vertex057 = [10, 11, 0] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks057_358 : ∀ x y : Option (Fin 18),
    lifted marked057 x y ↔ marked358 (insertion057_358 x) (insertion057_358 y) := by
  decide +kernel

def tail057_358 : List (Fin 18) := [9, 8, 7, 6, 5, 4, 3, 2, 1]

theorem lower057_358 : boundary057.reverse.rotate 10 =
    0 :: 10 :: tail057_358 := by decide +kernel

theorem upper057_358 :
    ((BoundaryTriangleRepair.ports (0 : Fin 18) 10 tail057_358).map
      insertion057_358).rotate 0 = boundary358.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend057_358
    (repair : RepairsContract graph358 marked358 boundary358.reverse) :
    RepairsContract graph057 marked057 boundary057.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower057_358]
  apply descent graph057 marked057 0 10 11 tail057_358
    (by decide +kernel) (by decide +kernel)
  exact transport insertion057_358 (lifted marked057) marked358 marks057_358
    _ _ 0 upper057_358 repair


def insertion058_075 : (subdivide graph058 6 5 14) ≃g graph075 where
  toEquiv := (finSuccEquiv' (6 : Fin 19)).symm
  map_rel_iff' := by decide +kernel

theorem triangle058_075 :
    (38 : Fin 80) ∈ ring058 ∧ table058.map.edge 38 = 39 ∧
      IsCyclicChain (fun x y => y = table058.map.node x) [39, 49, 40] ∧
      [39, 49, 40].map vertex058 = [5, 14, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks058_075 : ∀ x y : Option (Fin 18),
    lifted marked058 x y ↔ marked075 (insertion058_075 x) (insertion058_075 y) := by
  decide +kernel

def tail058_075 : List (Fin 18) := [4, 3, 2, 1, 0, 10, 9, 8, 7]

theorem lower058_075 : boundary058.reverse.rotate 4 =
    6 :: 5 :: tail058_075 := by decide +kernel

theorem upper058_075 :
    ((BoundaryTriangleRepair.ports (6 : Fin 18) 5 tail058_075).map
      insertion058_075).rotate 8 = boundary075.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend058_075
    (repair : RepairsContract graph075 marked075 boundary075.reverse) :
    RepairsContract graph058 marked058 boundary058.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower058_075]
  apply descent graph058 marked058 6 5 14 tail058_075
    (by decide +kernel) (by decide +kernel)
  exact transport insertion058_075 (lifted marked058) marked075 marks058_075
    _ _ 8 upper058_075 repair


def insertion121_144 : (subdivide graph121 7 8 13) ≃g graph144 where
  toEquiv := (finSuccEquiv' (8 : Fin 19)).symm
  map_rel_iff' := by decide +kernel

theorem triangle121_144 :
    (17 : Fin 80) ∈ ring121 ∧ table121.map.edge 17 = 16 ∧
      IsCyclicChain (fun x y => y = table121.map.node x) [16, 15, 18] ∧
      [16, 15, 18].map vertex121 = [8, 13, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks121_144 : ∀ x y : Option (Fin 18),
    lifted marked121 x y ↔ marked144 (insertion121_144 x) (insertion121_144 y) := by
  decide +kernel

def tail121_144 : List (Fin 18) := [9, 10, 0, 1, 2, 3, 4, 5, 6]

theorem lower121_144 : boundary121.reverse.rotate 10 =
    7 :: 8 :: tail121_144 := by decide +kernel

theorem upper121_144 :
    ((BoundaryTriangleRepair.ports (7 : Fin 18) 8 tail121_144).map
      insertion121_144).rotate 2 = boundary144.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend121_144
    (repair : RepairsContract graph144 marked144 boundary144.reverse) :
    RepairsContract graph121 marked121 boundary121.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower121_144]
  apply descent graph121 marked121 7 8 13 tail121_144
    (by decide +kernel) (by decide +kernel)
  exact transport insertion121_144 (lifted marked121) marked144 marks121_144
    _ _ 2 upper121_144 repair


def insertion122_139 : (subdivide graph122 7 6 14) ≃g graph139 where
  toEquiv := (finSuccEquiv' (7 : Fin 19)).symm
  map_rel_iff' := by decide +kernel

theorem triangle122_139 :
    (34 : Fin 80) ∈ ring122 ∧ table122.map.edge 34 = 35 ∧
      IsCyclicChain (fun x y => y = table122.map.node x) [35, 43, 36] ∧
      [35, 43, 36].map vertex122 = [6, 14, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks122_139 : ∀ x y : Option (Fin 18),
    lifted marked122 x y ↔ marked139 (insertion122_139 x) (insertion122_139 y) := by
  decide +kernel

def tail122_139 : List (Fin 18) := [5, 4, 3, 2, 1, 0, 10, 9, 8]

theorem lower122_139 : boundary122.reverse.rotate 3 =
    7 :: 6 :: tail122_139 := by decide +kernel

theorem upper122_139 :
    ((BoundaryTriangleRepair.ports (7 : Fin 18) 6 tail122_139).map
      insertion122_139).rotate 9 = boundary139.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend122_139
    (repair : RepairsContract graph139 marked139 boundary139.reverse) :
    RepairsContract graph122 marked122 boundary122.reverse := by
  apply rotate_back _ _ _ 3
  rw [lower122_139]
  apply descent graph122 marked122 7 6 14 tail122_139
    (by decide +kernel) (by decide +kernel)
  exact transport insertion122_139 (lifted marked122) marked139 marks122_139
    _ _ 9 upper122_139 repair


def insertion126_145 : (subdivide graph126 1 0 16) ≃g graph145 where
  toEquiv := (finSuccEquiv' (1 : Fin 19)).symm
  map_rel_iff' := by decide +kernel

theorem triangle126_145 :
    (53 : Fin 80) ∈ ring126 ∧ table126.map.edge 53 = 52 ∧
      IsCyclicChain (fun x y => y = table126.map.node x) [52, 51, 54] ∧
      [52, 51, 54].map vertex126 = [0, 16, 1] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks126_145 : ∀ x y : Option (Fin 18),
    lifted marked126 x y ↔ marked145 (insertion126_145 x) (insertion126_145 y) := by
  decide +kernel

def tail126_145 : List (Fin 18) := [10, 9, 8, 7, 6, 5, 4, 3, 2]

theorem lower126_145 : boundary126.reverse.rotate 9 =
    1 :: 0 :: tail126_145 := by decide +kernel

theorem upper126_145 :
    ((BoundaryTriangleRepair.ports (1 : Fin 18) 0 tail126_145).map
      insertion126_145).rotate 3 = boundary145.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend126_145
    (repair : RepairsContract graph145 marked145 boundary145.reverse) :
    RepairsContract graph126 marked126 boundary126.reverse := by
  apply rotate_back _ _ _ 9
  rw [lower126_145]
  apply descent graph126 marked126 1 0 16 tail126_145
    (by decide +kernel) (by decide +kernel)
  exact transport insertion126_145 (lifted marked126) marked145 marks126_145
    _ _ 3 upper126_145 repair


def insertion329_340 : (subdivide graph329 6 5 12) ≃g graph340 where
  toEquiv := (finSuccEquiv' (6 : Fin 18)).symm
  map_rel_iff' := by decide +kernel

theorem triangle329_340 :
    (36 : Fin 76) ∈ ring329 ∧ table329.map.edge 36 = 37 ∧
      IsCyclicChain (fun x y => y = table329.map.node x) [37, 51, 38] ∧
      [37, 51, 38].map vertex329 = [5, 12, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks329_340 : ∀ x y : Option (Fin 17),
    lifted marked329 x y ↔ marked340 (insertion329_340 x) (insertion329_340 y) := by
  decide +kernel

def tail329_340 : List (Fin 17) := [4, 3, 2, 1, 0, 9, 8, 7]

theorem lower329_340 : boundary329.reverse.rotate 4 =
    6 :: 5 :: tail329_340 := by decide +kernel

theorem upper329_340 :
    ((BoundaryTriangleRepair.ports (6 : Fin 17) 5 tail329_340).map
      insertion329_340).rotate 7 = boundary340.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend329_340
    (repair : RepairsContract graph340 marked340 boundary340.reverse) :
    RepairsContract graph329 marked329 boundary329.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower329_340]
  apply descent graph329 marked329 6 5 12 tail329_340
    (by decide +kernel) (by decide +kernel)
  exact transport insertion329_340 (lifted marked329) marked340 marks329_340
    _ _ 7 upper329_340 repair


def insertion336_357 : (subdivide graph336 7 6 13) ≃g graph357 where
  toEquiv := (finSuccEquiv' (7 : Fin 19)).symm
  map_rel_iff' := by decide +kernel

theorem triangle336_357 :
    (22 : Fin 80) ∈ ring336 ∧ table336.map.edge 22 = 23 ∧
      IsCyclicChain (fun x y => y = table336.map.node x) [23, 31, 24] ∧
      [23, 31, 24].map vertex336 = [6, 13, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks336_357 : ∀ x y : Option (Fin 18),
    lifted marked336 x y ↔ marked357 (insertion336_357 x) (insertion336_357 y) := by
  decide +kernel

def tail336_357 : List (Fin 18) := [5, 4, 3, 2, 1, 0, 10, 9, 8]

theorem lower336_357 : boundary336.reverse.rotate 4 =
    7 :: 6 :: tail336_357 := by decide +kernel

theorem upper336_357 :
    ((BoundaryTriangleRepair.ports (7 : Fin 18) 6 tail336_357).map
      insertion336_357).rotate 8 = boundary357.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend336_357
    (repair : RepairsContract graph357 marked357 boundary357.reverse) :
    RepairsContract graph336 marked336 boundary336.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower336_357]
  apply descent graph336 marked336 7 6 13 tail336_357
    (by decide +kernel) (by decide +kernel)
  exact transport insertion336_357 (lifted marked336) marked357 marks336_357
    _ _ 8 upper336_357 repair


def insertion337_358 : (subdivide graph337 7 6 13) ≃g graph358 where
  toEquiv := (finSuccEquiv' (7 : Fin 19)).symm
  map_rel_iff' := by decide +kernel

theorem triangle337_358 :
    (32 : Fin 80) ∈ ring337 ∧ table337.map.edge 32 = 33 ∧
      IsCyclicChain (fun x y => y = table337.map.node x) [33, 41, 34] ∧
      [33, 41, 34].map vertex337 = [6, 13, 7] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks337_358 : ∀ x y : Option (Fin 18),
    lifted marked337 x y ↔ marked358 (insertion337_358 x) (insertion337_358 y) := by
  decide +kernel

def tail337_358 : List (Fin 18) := [5, 4, 3, 2, 1, 0, 10, 9, 8]

theorem lower337_358 : boundary337.reverse.rotate 4 =
    7 :: 6 :: tail337_358 := by decide +kernel

theorem upper337_358 :
    ((BoundaryTriangleRepair.ports (7 : Fin 18) 6 tail337_358).map
      insertion337_358).rotate 8 = boundary358.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend337_358
    (repair : RepairsContract graph358 marked358 boundary358.reverse) :
    RepairsContract graph337 marked337 boundary337.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower337_358]
  apply descent graph337 marked337 7 6 13 tail337_358
    (by decide +kernel) (by decide +kernel)
  exact transport insertion337_358 (lifted marked337) marked358 marks337_358
    _ _ 8 upper337_358 repair


def insertion342_358 : (subdivide graph342 1 0 16) ≃g graph358 where
  toEquiv := (finSuccEquiv' (1 : Fin 19)).symm
  map_rel_iff' := by decide +kernel

theorem triangle342_358 :
    (47 : Fin 80) ∈ ring342 ∧ table342.map.edge 47 = 46 ∧
      IsCyclicChain (fun x y => y = table342.map.node x) [46, 45, 48] ∧
      [46, 45, 48].map vertex342 = [0, 16, 1] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks342_358 : ∀ x y : Option (Fin 18),
    lifted marked342 x y ↔ marked358 (insertion342_358 x) (insertion342_358 y) := by
  decide +kernel

def tail342_358 : List (Fin 18) := [10, 9, 8, 7, 6, 5, 4, 3, 2]

theorem lower342_358 : boundary342.reverse.rotate 10 =
    1 :: 0 :: tail342_358 := by decide +kernel

theorem upper342_358 :
    ((BoundaryTriangleRepair.ports (1 : Fin 18) 0 tail342_358).map
      insertion342_358).rotate 2 = boundary358.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend342_358
    (repair : RepairsContract graph358 marked358 boundary358.reverse) :
    RepairsContract graph342 marked342 boundary342.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower342_358]
  apply descent graph342 marked342 1 0 16 tail342_358
    (by decide +kernel) (by decide +kernel)
  exact transport insertion342_358 (lifted marked342) marked358 marks342_358
    _ _ 2 upper342_358 repair


def insertion402_410 : (subdivide graph402 0 1 16) ≃g graph410 where
  toEquiv := (finSuccEquiv' (1 : Fin 19)).symm
  map_rel_iff' := by decide +kernel

theorem triangle402_410 :
    (48 : Fin 80) ∈ ring402 ∧ table402.map.edge 48 = 49 ∧
      IsCyclicChain (fun x y => y = table402.map.node x) [49, 57, 50] ∧
      [49, 57, 50].map vertex402 = [1, 16, 0] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks402_410 : ∀ x y : Option (Fin 18),
    lifted marked402 x y ↔ marked410 (insertion402_410 x) (insertion402_410 y) := by
  decide +kernel

def tail402_410 : List (Fin 18) := [2, 3, 4, 5, 6, 7, 8, 9, 10]

theorem lower402_410 : boundary402.reverse.rotate 2 =
    0 :: 1 :: tail402_410 := by decide +kernel

theorem upper402_410 :
    ((BoundaryTriangleRepair.ports (0 : Fin 18) 1 tail402_410).map
      insertion402_410).rotate 10 = boundary410.reverse := by decide +kernel

/-- All selected old edges, including exterior attachments, are retained. -/
theorem descend402_410
    (repair : RepairsContract graph410 marked410 boundary410.reverse) :
    RepairsContract graph402 marked402 boundary402.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower402_410]
  apply descent graph402 marked402 0 1 16 tail402_410
    (by decide +kernel) (by decide +kernel)
  exact transport insertion402_410 (lifted marked402) marked410 marks402_410
    _ _ 10 upper402_410 repair


theorem base073 : CfReducible selected073 := by
  change CfReducible cf073
  exact Bulk.Hyb072.reducible 72 (by decide) (by decide)

theorem repair073 : RepairsContract graph073 marked073 boundary073.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base073.coclosure et ((source073 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace073 es).mp hs,ho⟩


theorem base075 : CfReducible selected075 := by
  change CfReducible cf075
  exact Bulk.Cfg074.reducible 74 (by decide) (by decide)

theorem repair075 : RepairsContract graph075 marked075 boundary075.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base075.coclosure et ((source075 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace075 es).mp hs,ho⟩


theorem base139 : CfReducible selected139 := by
  change CfReducible cf139
  exact Bulk.Hyb138.reducible 138 (by decide) (by decide)

theorem repair139 : RepairsContract graph139 marked139 boundary139.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base139.coclosure et ((source139 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace139 es).mp hs,ho⟩


theorem base144 : CfReducible selected144 := by
  change CfReducible cf144
  exact Bulk.Hyb143.reducible 143 (by decide) (by decide)

theorem repair144 : RepairsContract graph144 marked144 boundary144.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base144.coclosure et ((source144 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace144 es).mp hs,ho⟩


theorem base145 : CfReducible selected145 := by
  change CfReducible cf145
  exact Bulk.Hyb144.reducible 144 (by decide) (by decide)

theorem repair145 : RepairsContract graph145 marked145 boundary145.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base145.coclosure et ((source145 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace145 es).mp hs,ho⟩


theorem base340 : CfReducible selected340 := by
  change CfReducible cf340
  exact Bulk.Cfg339.reducible 339 (by decide) (by decide)

theorem repair340 : RepairsContract graph340 marked340 boundary340.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base340.coclosure et ((source340 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace340 es).mp hs,ho⟩


theorem base357 : CfReducible selected357 := by
  change CfReducible cf357
  exact Bulk.Cfg356.reducible 356 (by decide) (by decide)

theorem repair357 : RepairsContract graph357 marked357 boundary357.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base357.coclosure et ((source357 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace357 es).mp hs,ho⟩


theorem base358 : CfReducible selected358 := by
  change CfReducible cf358
  exact Bulk.Cfg357.reducible 357 (by decide) (by decide)

theorem repair358 : RepairsContract graph358 marked358 boundary358.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base358.coclosure et ((source358 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace358 es).mp hs,ho⟩


theorem base410 : CfReducible selected410 := by
  change CfReducible cf410
  exact Bulk.Cfg409.reducible 409 (by decide) (by decide)

theorem repair410 : RepairsContract graph410 marked410 boundary410.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base410.coclosure et ((source410 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace410 es).mp hs,ho⟩


theorem repair052 : RepairsContract graph052 marked052 boundary052.reverse :=
  descend052_073 repair073

theorem reducible052 : CfReducible selected052 := by
  refine ⟨valid052,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair052 et ((source052 et).mp ht) outside closed start
  exact ⟨es,(ringTrace052 es).mpr hs,ho⟩


theorem repair054 : RepairsContract graph054 marked054 boundary054.reverse :=
  descend054_075 repair075

theorem reducible054 : CfReducible selected054 := by
  refine ⟨valid054,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair054 et ((source054 et).mp ht) outside closed start
  exact ⟨es,(ringTrace054 es).mpr hs,ho⟩


theorem repair057 : RepairsContract graph057 marked057 boundary057.reverse :=
  descend057_358 repair358

theorem reducible057 : CfReducible selected057 := by
  refine ⟨valid057,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair057 et ((source057 et).mp ht) outside closed start
  exact ⟨es,(ringTrace057 es).mpr hs,ho⟩


theorem repair058 : RepairsContract graph058 marked058 boundary058.reverse :=
  descend058_075 repair075

theorem reducible058 : CfReducible selected058 := by
  refine ⟨valid058,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair058 et ((source058 et).mp ht) outside closed start
  exact ⟨es,(ringTrace058 es).mpr hs,ho⟩


theorem repair121 : RepairsContract graph121 marked121 boundary121.reverse :=
  descend121_144 repair144

theorem reducible121 : CfReducible selected121 := by
  refine ⟨valid121,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair121 et ((source121 et).mp ht) outside closed start
  exact ⟨es,(ringTrace121 es).mpr hs,ho⟩


theorem repair122 : RepairsContract graph122 marked122 boundary122.reverse :=
  descend122_139 repair139

theorem reducible122 : CfReducible selected122 := by
  refine ⟨valid122,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair122 et ((source122 et).mp ht) outside closed start
  exact ⟨es,(ringTrace122 es).mpr hs,ho⟩


theorem repair126 : RepairsContract graph126 marked126 boundary126.reverse :=
  descend126_145 repair145

theorem reducible126 : CfReducible selected126 := by
  refine ⟨valid126,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair126 et ((source126 et).mp ht) outside closed start
  exact ⟨es,(ringTrace126 es).mpr hs,ho⟩


theorem repair329 : RepairsContract graph329 marked329 boundary329.reverse :=
  descend329_340 repair340

theorem reducible329 : CfReducible selected329 := by
  refine ⟨valid329,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair329 et ((source329 et).mp ht) outside closed start
  exact ⟨es,(ringTrace329 es).mpr hs,ho⟩


theorem repair336 : RepairsContract graph336 marked336 boundary336.reverse :=
  descend336_357 repair357

theorem reducible336 : CfReducible selected336 := by
  refine ⟨valid336,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair336 et ((source336 et).mp ht) outside closed start
  exact ⟨es,(ringTrace336 es).mpr hs,ho⟩


theorem repair337 : RepairsContract graph337 marked337 boundary337.reverse :=
  descend337_358 repair358

theorem reducible337 : CfReducible selected337 := by
  refine ⟨valid337,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair337 et ((source337 et).mp ht) outside closed start
  exact ⟨es,(ringTrace337 es).mpr hs,ho⟩


theorem repair342 : RepairsContract graph342 marked342 boundary342.reverse :=
  descend342_358 repair358

theorem reducible342 : CfReducible selected342 := by
  refine ⟨valid342,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair342 et ((source342 et).mp ht) outside closed start
  exact ⟨es,(ringTrace342 es).mpr hs,ho⟩


theorem repair402 : RepairsContract graph402 marked402 boundary402.reverse :=
  descend402_410 repair410

theorem reducible402 : CfReducible selected402 := by
  refine ⟨valid402,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair402 et ((source402 et).mp ht) outside closed start
  exact ⟨es,(ringTrace402 es).mpr hs,ho⟩


/-! The retained-edge condition is insufficient for quotient validity.
These rejected inherited contracts force adjacent boundary vertices equal. -/

def rejectedContract329 : Config := { cf329 with contract := [19, 21, 22] }

theorem rejectedDecoder329 : (contractCtree rejectedContract329).isSome = false := by
  decide +kernel

def rejectedMarks329 (x y : Fin 17) : Prop :=
  (x=4 ∧ y=13) ∨
  (x=13 ∧ y=4) ∨
  (x=5 ∧ y=13) ∨
  (x=13 ∧ y=5) ∨
  (x=10 ∧ y=13) ∨
  (x=13 ∧ y=10)
instance (x y) : Decidable (rejectedMarks329 x y) := by
  unfold rejectedMarks329; infer_instance


def rejectedDarts329 : List (Fin 76) := [48, 61, 65]

theorem rejectedMarksExact329 : ∀ d : Fin 76,
    rejectedMarks329 (vertex329 d) (vertex329 (table329.map.edge d)) ↔
      d ∈ table329.map.insertE rejectedDarts329 := by decide +kernel

set_option maxHeartbeats 4000000 in
-- Decode the rejected native selection without any colouring certificate.
theorem rejectedNativeContract329 :
    (cfcontract rejectedContract329).map realization329.numbering = rejectedDarts329 := by
  unfold cfcontract
  erw [← listMask_map, enumeration329]
  decide +kernel

/-- The proposed inherited source has no complete contracted assignment. -/
theorem rejectedSource329 : ¬ Nonempty (Assignment graph329 rejectedMarks329) := by
  rintro ⟨k⟩
  have left : k.val 5 = k.val 13 :=
    (k.property 5 13 (by decide +kernel)).mpr (by decide +kernel)
  have right : k.val 4 = k.val 13 :=
    (k.property 4 13 (by decide +kernel)).mpr (by decide +kernel)
  have equal := (k.property 5 4 (by decide +kernel)).mp (left.trans right.symm)
  exact (by decide +kernel : ¬ rejectedMarks329 5 4) equal

def rejectedContract340 : Config := { cf340 with contract := [20, 22, 23] }

theorem rejectedDecoder340 : (contractCtree rejectedContract340).isSome = false := by
  decide +kernel

def rejectedMarks340 (x y : Fin 18) : Prop :=
  (x=4 ∧ y=14) ∨
  (x=14 ∧ y=4) ∨
  (x=5 ∧ y=14) ∨
  (x=14 ∧ y=5) ∨
  (x=11 ∧ y=14) ∨
  (x=14 ∧ y=11)
instance (x y) : Decidable (rejectedMarks340 x y) := by
  unfold rejectedMarks340; infer_instance


def rejectedDarts340 : List (Fin 80) := [52, 65, 69]

theorem rejectedMarksExact340 : ∀ d : Fin 80,
    rejectedMarks340 (vertex340 d) (vertex340 (table340.map.edge d)) ↔
      d ∈ table340.map.insertE rejectedDarts340 := by decide +kernel

set_option maxHeartbeats 4000000 in
-- Decode the rejected native selection without any colouring certificate.
theorem rejectedNativeContract340 :
    (cfcontract rejectedContract340).map realization340.numbering = rejectedDarts340 := by
  unfold cfcontract
  erw [← listMask_map, enumeration340]
  decide +kernel

/-- The proposed inherited source has no complete contracted assignment. -/
theorem rejectedSource340 : ¬ Nonempty (Assignment graph340 rejectedMarks340) := by
  rintro ⟨k⟩
  have left : k.val 5 = k.val 14 :=
    (k.property 5 14 (by decide +kernel)).mpr (by decide +kernel)
  have right : k.val 4 = k.val 14 :=
    (k.property 4 14 (by decide +kernel)).mpr (by decide +kernel)
  have equal := (k.property 5 4 (by decide +kernel)).mp (left.trans right.symm)
  exact (by decide +kernel : ¬ rejectedMarks340 5 4) equal

end FourColor.SkeletonSecondRepair
