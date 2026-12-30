import MettapediaFourColor.ShortBoundaryFourLarge
import MettapediaFourColor.StraightAngleFinish

/-!
# Conditional descent for twelve vertices of degree above six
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

include sphere core in
theorem twelve_reduced (lib : Pay.Angle.Endgame) (cap : Capped G) (smaller : FewerDarts G)
    (few : (LargeFaces G).card ≤ 12) : G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core (unique_edges (D) (S) g conn.1)
  apply Straight.Sphere.twelve_tait (D) (S) g conn lib
  · exact @erase_map V _ G _ (dual (D) (S)) (fun v => perimeterNeighbours _ v)
      f inj deg (erasure rotation sphere core smaller)
  · exact (@large_map V _ G _ _ (dual (D) (S)) (fun v => perimeterNeighbours _ v)
      f inj (fun v => (deg v).le)).trans few

include sphere in
/-- The palette is on local labels of maximum degree ten. The
triangulation here may have arbitrarily large vertex degrees. -/
theorem twelve_large_of_palette (lib : Pay.Angle.Endgame)
    (few : (LargeFaces G).card ≤ 12) : G.Colorable 4 :=
  descent_by_large_count 12 (fun r geo reduced cap smaller bound =>
    twelve_reduced r geo reduced lib cap smaller bound) _ G rotation sphere few rfl

end
end FourColor.ShortBoundary
