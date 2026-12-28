import MettapediaFourColor.ShortBoundaryFourLarge
import MettapediaFourColor.StraightPoleCrowdedGain

/-!
# Local tests on a reduced core under full smaller-map induction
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

set_option maxHeartbeats 600000 in
include sphere core in
/-- Hypotheses about the large-vertex graph apply only to this reduced core.
The smaller spheres need only have no more large vertices. -/
theorem opening_reduced (cap : Capped G) (smaller : FewerDarts G)
    (test : ∀ (g : Augment.Geometry (H)) (u : CubicDualInternallySixConnected H),
      @rimCapacity _ _ (dual (D) (S)) (fun v => perimeterNeighbours _ v) < 120 ∨
      @HasWindow _ (dual (D) (S)) (fun v => perimeterNeighbours _ v) (Port.Height.Flood.turn (D) (S) (unique_edges (D) (S) g u.1))) :
    G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core (unique_edges (D) (S) g conn.1)
  have erase := @erase_map V _ G _ (dual (D) (S)) (fun v => perimeterNeighbours _ v)
    f inj deg (erasure rotation sphere core smaller)
  rcases test g conn with low|hit
  · exact Straight.Sphere.rimCapacity_tait (D) (S) g conn erase low
  exact Straight.Sphere.window_of_erase (D) (S) g conn erase hit

end
end FourColor.ShortBoundary
