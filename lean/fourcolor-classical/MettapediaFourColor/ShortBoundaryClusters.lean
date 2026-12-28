import MettapediaFourColor.ShortBoundaryBudget
import MettapediaFourColor.StraightPoleSpanning

/-!
# Geometric tests using edges between large vertices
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

include sphere in
theorem no_three_colourable (small : TwoIndependent G (LargeFaces G)) : G.Colorable 4 :=
  budget_colourable rotation sphere (independent_budget small)

include sphere in
theorem six_with_edges (few : (LargeFaces G).card ≤ 6) (test : rimCapacity G < 120) :
    G.Colorable 4 :=
  budget_colourable rotation sphere (budget_six few test)

include sphere in
theorem spanning_colourable {d : ℕ} (rate : d = 2 ∨ d = 3 ∨ d = 4)
    (few : (LargeFaces G).card ≤ d+5) (graph : RegularSpanning G d) :
    G.Colorable 4 :=
  budget_colourable rotation sphere (regular_budget rate few graph)

end
end FourColor.ShortBoundary
