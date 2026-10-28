import MettapediaFourColor.SkeletonAlignedInputs
import MettapediaFourColor.ConfigurationContractRepair
import FourColor.Bulk.Cfg.Grp13_06

/-!
# A shared repair through a nontrivial embedded-core alignment

The complete vertex permutation aligns R246's boundary-triangle expansion
with the actual native R261 graph. All three selected edges, the complete
contracted assignment and the ordered boundary are transported together.
The argument uses the existing triangle law and R261's retained certificate.
-/

namespace FourColor.SkeletonAlignedRepair

open Color SkeletonAlignedInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768


def marked246 (x y : Fin 20) : Prop :=
  (x=0 ∧ y=12) ∨ (x=12 ∧ y=0) ∨
  (x=10 ∧ y=12) ∨ (x=12 ∧ y=10) ∨
  (x=12 ∧ y=15) ∨ (x=15 ∧ y=12)
instance (x y) : Decidable (marked246 x y) := by unfold marked246; infer_instance

theorem marks246 : ∀ d : Fin 90,
    marked246 (vertex246 d) (vertex246 (table246.map.edge d)) ↔
      d ∈ table246.map.insertE darts246 := by decide +kernel

theorem source246 (et : List Color) :
    (cfmap selected246).map.CcRingTrace (cfcontract selected246)
      (cfring selected246).reverse et ↔
      ContractTrace graph246 marked246 boundary246.reverse et := by
  rw [contractTrace246]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces246 marked246 darts246
      marks246).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces246 marked246 darts246
      marks246 k,hk⟩


def marked261 (x y : Fin 21) : Prop :=
  (x=4 ∧ y=16) ∨ (x=16 ∧ y=4) ∨
  (x=6 ∧ y=16) ∨ (x=16 ∧ y=6) ∨
  (x=13 ∧ y=16) ∨ (x=16 ∧ y=13)
instance (x y) : Decidable (marked261 x y) := by unfold marked261; infer_instance

theorem marks261 : ∀ d : Fin 94,
    marked261 (vertex261 d) (vertex261 (table261.map.edge d)) ↔
      d ∈ table261.map.insertE darts261 := by decide +kernel

theorem source261 (et : List Color) :
    (cfmap selected261).map.CcRingTrace (cfcontract selected261)
      (cfring selected261).reverse et ↔
      ContractTrace graph261 marked261 boundary261.reverse et := by
  rw [contractTrace261]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces261 marked261 darts261
      marks261).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces261 marked261 darts261
      marks261 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance

/-- Relabel every old vertex and the inserted boundary vertex together. -/
def relabel : Fin 21 ≃ Fin 21 where
  toFun := ConfigurationTable.lookup "GHIJKLMABCEFQTRNPUOSD"
  invFun := ConfigurationTable.lookup "HIJUKLABCDEFGPSQMOTNR"
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion : (subdivide graph246 10 9 13) ≃g graph261 where
  toEquiv := (finSuccEquiv' (20 : Fin 21)).symm.trans relabel
  map_rel_iff' := by decide +kernel

theorem nativeTriangle :
    (22 : Fin 90) ∈ ring246 ∧ table246.map.edge 22 = 23 ∧
      IsCyclicChain (fun x y => y = table246.map.node x) [23, 31, 24] ∧
      [23, 31, 24].map vertex246 = [9, 13, 10] := by
  unfold IsCyclicChain
  decide +kernel

theorem marksTransport : ∀ x y : Option (Fin 20),
    lifted marked246 x y ↔ marked261 (insertion x) (insertion y) := by
  decide +kernel

def tail : List (Fin 20) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 11]

theorem lower : boundary246.reverse.rotate 2 =
    10 :: 9 :: tail := by decide +kernel

theorem upper :
    ((BoundaryTriangleRepair.ports (10 : Fin 20) 9 tail).map insertion).rotate
      4 = boundary261.reverse := by decide +kernel

theorem base261 : CfReducible selected261 := by
  change CfReducible cf261
  exact Bulk.Cfg260.reducible 260 (by decide) (by decide)

theorem repair261 : RepairsContract graph261 marked261 boundary261.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base261.coclosure et ((source261 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace261 es).mp hs,ho⟩

theorem repair246 : RepairsContract graph246 marked246 boundary246.reverse := by
  apply rotate_back _ _ _ 2
  rw [lower]
  apply descent graph246 marked246 10 9 13 tail
    (by decide +kernel) (by decide +kernel)
  exact transport insertion (lifted marked246) marked261 marksTransport
    _ _ 4 upper repair261

theorem reducible246 : CfReducible selected246 := by
  refine ⟨valid246,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair246 et ((source246 et).mp ht) outside closed start
  exact ⟨es,(ringTrace246 es).mpr hs,ho⟩

end FourColor.SkeletonAlignedRepair
