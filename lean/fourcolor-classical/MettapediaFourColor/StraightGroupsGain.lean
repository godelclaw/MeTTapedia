import MettapediaFourColor.LocalPortPlateGroups
import MettapediaFourColor.StraightFringeGain

/-!
# Disks in any number of connected groups of pentagons
-/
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


theorem program_windows : Plate.WindowsFor B := by
  intro P z h
  let a := geometry D sph (unique_edges D sph g six.1) g six
  rcases h.readout with u|⟨u,v,b,k⟩
  · exact plate_divides D sph _ g a u h.room h.joined
  exact Plate.back_disk (plate_divides D sph _ g a (u.backwards v) b k)

theorem program_colour (supplied : ∃ s, Plate.Program B s ∧ (Fringe.tax H s).card < 12) :
    TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  obtain ⟨_,u,few⟩ := supplied
  obtain ⟨q,b⟩ := u.colour (basic_atlas D sph shared g a) (seven_cuts D sph shared g)
    (star_cuts D sph shared g a) (program_windows D sph g six) (fringe_windows D sph g six)
    (Port.Height.Flood.connected D sph).preconnected (dual_euler D sph g six) few
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  exact read.colour sph g b

/-- Count the pentagons belonging to groups which contain no pair
of triangles sharing an edge on four pentagons. No bound on the number
of other groups, their diameters, or the sizes of other faces is used. -/
theorem groups_colour (few : (Plate.missed H).card < 12) : TaitColorable G :=
  program_colour D sph g six (Plate.cover_groups
    (geometry D sph (unique_edges D sph g six.1) g six) few)

theorem groups_gain (few : (Plate.missed H).card < 12)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (groups_colour D sph g six few)

theorem cooperative_colour
    (few : (Fringe.tax H (Fringe.arena B (Plate.centresOfPairs H))).card < 12) :
    TaitColorable G :=
  program_colour D sph g six (Plate.cover_pairs
    (geometry D sph (unique_edges D sph g six.1) g six) few)

theorem cooperative_gain
    (few : (Fringe.tax H (Fringe.arena B (Plate.centresOfPairs H))).card < 12)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (cooperative_colour D sph g six few)

end
end Sphere
end FourColor.Augment.Local.Straight
