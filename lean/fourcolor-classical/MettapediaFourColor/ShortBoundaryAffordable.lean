import MettapediaFourColor.ShortBoundaryFaithful
import MettapediaFourColor.StraightPoleGuards

/-!
# Preserving the twenty-unit allowance through deletion and duality
-/
namespace FourColor.ShortBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24VertexSideReassembly
open GoertzelV24RotationSystemPrimalFaceTransport GoertzelV24SimpleGraphTaitBridge
open L0NativeMinimumPerimeter
open IntrinsicCliqueAtoms FourCycleDescent NativeTriangularDual
open GoertzelV24FaceBoundaryLinearAlgebra GoertzelV24OrbitFaceCycleSpaceEquality
open GoertzelV24PrimalCycleSpace

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem
variable (core : Core G)
local notation "H" => graph rotation sphere
local notation "N" => native rotation sphere
local notation "D" => data rotation sphere (low core)
local notation "P" => primalDartEquiv N (simple rotation sphere (low core))
local notation "RS" => Data.toRotationSystem H D
local notation "S" => graph_geometry rotation sphere (low core)
set_option synthInstance.maxSize 4096

open Augment.Local Augment.Local.Port.Height.Flood

open Straight.Surround

variable {W : Type} [Fintype W] {K : SimpleGraph W} [K.LocallyFinite]

omit [Fintype W] in
theorem forty_image {U : Type} (A : SimpleGraph U) (s : Finset W) (j : W ↪ U)
    (keep : ∀ x ∈ s, ∀ y ∈ s, A.Adj (j x) (j y) → K.Adj x y) :
    fairBill K s ≤ fairBill A (s.map j) := by
  unfold fairBill
  rw [Finset.sum_map]
  apply Finset.sum_le_sum
  intro x hx
  apply fortyFee_anti
  rw [← Finset.card_map (f := j) (s := links K s x)]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨mem,edge⟩ := Finset.mem_filter.mp hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp mem
  exact Finset.mem_map.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,keep x hx y hy edge⟩,rfl⟩

omit [DecidableEq V] in
theorem affordable_kept (kept : KeepsLarge G K) (h : Affordable G) : Affordable K := by
  obtain ⟨j,bound,edge⟩ := kept
  intro s sub
  have large (x : W) (m : x ∈ s) : 7 ≤ (K.neighborSet x).ncard := by
    rw [ncardDegree]
    exact (Finset.mem_filter.mp (sub m)).2
  refine lt_of_le_of_lt (forty_image G s j
    (fun x mx y my => edge _ _ (large x mx) (large y my))) (h _ ?_)
  intro x mem
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp mem
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(bound _ (large y hy)).trans_eq (ncardDegree G _)⟩

end
end FourColor.ShortBoundary
