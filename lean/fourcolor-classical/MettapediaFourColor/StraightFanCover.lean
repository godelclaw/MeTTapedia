import MettapediaFourColor.LocalPortPlateFanCover
import MettapediaFourColor.StraightGroupsGain

/-! # Colouring through arbitrary overlapping fan and triangle disks -/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood

attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G)

local notation "H" => (dual D sph)

open Surround Port.Wheel Surround.EndCount
open BareRim Pentads
open Pentads.Curvature Port.Wheel.Parallel Port.Wheel.Parallel.Junction
open Surround.Hinge.Branch.Wide

variable (six : CubicDualInternallySixConnected G)
include g six

local notation "B" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

open Curvature Port.Wheel.Parallel.Ternary.Window

theorem fan_cover (few : (Fringe.tax H (Fringe.arena B (Plate.anchors B))).card < 12) :
    TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  obtain ⟨q,b⟩ := Plate.cover_fans
    (basic_atlas D sph shared g a) (seven_cuts D sph shared g)
    (star_cuts D sph shared g a) (program_windows D sph g six) (fringe_windows D sph g six)
    (Port.Height.Flood.connected D sph).preconnected (dual_euler D sph g six) few
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  exact read.colour sph g b

theorem fan_groups (few : (Plate.outstanding B).card < 12) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  obtain ⟨q,b⟩ := Plate.cover_components
    (basic_atlas D sph shared g a) (seven_cuts D sph shared g)
    (star_cuts D sph shared g a) (program_windows D sph g six) (fringe_windows D sph g six)
    (Port.Height.Flood.connected D sph).preconnected (dual_euler D sph g six) few
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  exact read.colour sph g b

theorem fan_cover_gain (few : (Fringe.tax H (Fringe.arena B (Plate.anchors B))).card < 12)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (fan_cover D sph g six few)

theorem fan_groups_gain (few : (Plate.outstanding B).card < 12)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (fan_groups D sph g six few)

end
end Sphere
end FourColor.Augment.Local.Straight
