import MettapediaFourColor.SkeletonDegreeInputs
import MettapediaFourColor.ConfigurationContractRepair
import FourColor.Bulk.Cfg.Hyb094

/-!
# Sharing a contraction proof across a prescribed-degree change

Configurations 80 and 95 have the same eight-vertex interior skeleton.
The latter subdivides one actual boundary triangle and uses the same
interior contracted edge. Its reference certificate supplies the former's
repair by the uniform contraction-descent law. No independent certificate
for configuration 80 is used.

Only this boundary-triangle change is asserted here. Degree changes that
merge exterior attachments need a separate law.
-/

namespace FourColor.SkeletonDegreeRepair

open Color SkeletonDegreeInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

def marked080 (x y : Fin 20) : Prop := (x=12 ∧ y=17) ∨ (x=17 ∧ y=12)
def marked095 (x y : Fin 21) : Prop := (x=13 ∧ y=18) ∨ (x=18 ∧ y=13)
instance (x y) : Decidable (marked080 x y) := by unfold marked080; infer_instance
instance (x y) : Decidable (marked095 x y) := by unfold marked095; infer_instance

theorem marks080 : ∀ d : Fin 90,
    marked080 (vertex080 d) (vertex080 (table080.map.edge d)) ↔
      d ∈ table080.map.insertE darts080 := by decide +kernel
theorem marks095 : ∀ d : Fin 94,
    marked095 (vertex095 d) (vertex095 (table095.map.edge d)) ↔
      d ∈ table095.map.insertE darts095 := by decide +kernel

theorem source080 (et : List Color) :
    (cfmap cf080).map.CcRingTrace (cfcontract cf080) (cfring cf080).reverse et ↔
      ContractTrace graph080 marked080 boundary080.reverse et := by
  rw [contractTrace080]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces080 marked080 darts080
      marks080).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces080 marked080 darts080
      marks080 k,hk⟩

theorem source095 (et : List Color) :
    (cfmap cf095).map.CcRingTrace (cfcontract cf095) (cfring cf095).reverse et ↔
      ContractTrace graph095 marked095 boundary095.reverse et := by
  rw [contractTrace095]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces095 marked095 darts095
      marks095).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces095 marked095 darts095
      marks095 k,hk⟩

local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance

/-- The new vertex has boundary index ten; retained vertices keep
their complete adjacency, including the common contracted edge. -/
def insertion : (subdivide graph080 9 10 14) ≃g graph095 where
  toEquiv := (finSuccEquiv' (10 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

/-- The graph operation occurs at an actual boundary edge and its incident
inner triangle in the reference rotation system. -/
theorem triangle080 :
    (17 : Fin 90) ∈ ring080 ∧ table080.map.edge 17 = 16 ∧
      IsCyclicChain (fun x y => y = table080.map.node x) [16,15,18] ∧
      [16,15,18].map vertex080 = [10,14,9] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks_insertion : ∀ x y : Option (Fin 20),
    lifted marked080 x y ↔ marked095 (insertion x) (insertion y) := by decide +kernel

def tail : List (Fin 20) := [11,0,1,2,3,4,5,6,7,8]

theorem lower_alignment : boundary080.reverse.rotate 11 = 9 :: 10 :: tail := by
  decide +kernel

theorem upper_alignment :
    ((BoundaryTriangleRepair.ports (9 : Fin 20) 10 tail).map insertion).rotate 2 =
      boundary095.reverse := by decide +kernel

theorem base095 : CfReducible cf095 := by
  exact Bulk.Hyb094.reducible 94 (by decide) (by decide)

theorem repair095 : RepairsContract graph095 marked095 boundary095.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base095.coclosure et ((source095 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace095 es).mp hs,ho⟩

/-- The source certificate is consumed through an actual shared graph field,
then restricted after one boundary split on the same exterior. -/
theorem repair080 : RepairsContract graph080 marked080 boundary080.reverse := by
  apply rotate_back _ _ _ 11
  rw [lower_alignment]
  apply descent graph080 marked080 9 10 14 tail (by decide +kernel) (by decide +kernel)
  exact transport insertion (lifted marked080) marked095 marks_insertion
    _ _ 2 upper_alignment repair095

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contraction decoder, without the original repair ranks.
/-- This checks only the reference contraction's geometry, not a repair rank
or a separate reducibility certificate. -/
theorem valid080 : (cfmap cf080).map.ValidContract (cfring cf080) (cfcontract cf080) := by
  have hs : (contractCtree cf080).isSome = true := by decide +kernel
  cases hc : contractCtree cf080 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1

/-- Configuration 80 inherits configuration 95's contraction repair. -/
theorem reducible080 : CfReducible cf080 := by
  refine ⟨valid080,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair080 et ((source080 et).mp ht) outside closed start
  exact ⟨es,(ringTrace080 es).mpr hs,ho⟩

end FourColor.SkeletonDegreeRepair
