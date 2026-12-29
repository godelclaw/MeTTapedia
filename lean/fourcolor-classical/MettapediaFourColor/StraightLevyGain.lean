import MettapediaFourColor.LocalPortLevyRepair
import MettapediaFourColor.StraightRayGain

/-! # Colouring with a large connected group of pentagons -/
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

variable {s : Finset (Face D)}
open Curvature.Levy

variable (sub : s ⊆ Fives (dual D sph)) (outside : OpenNear D sph s)
include sub outside

theorem gaps_clear (closed : Ray.Closed H s) (fail : ¬TaitColorable G) :
    Curvature.Seam.Clear B s := by
  let a := geometry D sph (unique_edges D sph g six.1) g six
  have band : Curvature.Seam.Band H s :=
    ⟨fun _ h => (Finset.mem_filter.mp (sub h)).2,closed⟩
  have no : ¬ Curvature.Seam.Split B s :=
    fun t => fail (seam_split_of_open D sph g six sub outside t)
  have no' : ¬ Curvature.Seam.Split (Plate.reflect B) s := by
    rintro ⟨z,r,deg,o,e,m1,m2,m5,m6⟩
    exact no ⟨z,_,deg,backRow o 0,e,m6,m5,m2,m1⟩
  have stop := fun t => fail (seam_tile_of_open D sph g six (s := s) outside t)
  exact ⟨Curvature.Seam.band_gaps a band no fun t => stop (.inl t),
    Curvature.Seam.band_gaps (Plate.reflect_geo a) band no' fun t => stop (.inr t)⟩

/-- Only fields at the sites adjacent to the chosen set of pentagons
are used. Each repair starts with just one such field. -/
theorem levy_solve (closed : Ray.Closed H s) (limit : Levy.balance H s < 36) :
    TaitColorable G := by
  by_contra fail
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  have disks : MultiDisks a := multi_disks D sph shared g a
  have bad : ¬∃ q, Vertex.Proper H q := by
    rintro ⟨q,proper⟩
    exact fail (Chamber.colour (D := D) (q := q) sph g
      (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))
  exact limit.not_ge (Levy.necessary a (dual_euler D sph g six) sub closed
    (ray_clear D sph g six sub outside fail) (gaps_clear D sph g six sub outside closed fail)
    (fun t => fail (ray_finish D sph g six sub outside t))
    (fun t => bad (broken_field a sub outside disks t))
    (fun t => bad (elbow_field a sub outside disks (arc_disks D sph shared g a) t)))

omit outside in
/-- Removing the triangle and branch restrictions. The graph supplies
the exterior colours through connectedness and the remote bound. -/
theorem levy_colour (linked : ((H).induce (s : Set _)).Preconnected)
    (closed : Ray.Closed H s) (few : (Fives H \ s).card < 6) : TaitColorable G := by
  let k := together_of_induce linked
  have remote : (Curvature.remote H s).card < 6 := by
    refine lt_of_le_of_lt (Finset.card_le_card ?_) few
    intro x m
    obtain ⟨a,b,c,_⟩ := Finset.mem_filter.mp m
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨a,c⟩,b⟩
  have start : OpenNear D sph s := fun _ => seam_opening D sph g six k sub remote
  let a := geometry D sph (unique_edges D sph g six.1) g six
  exact levy_solve D sph g six sub start closed (Levy.connected a
    (Port.Height.Flood.connected D sph).preconnected (dual_euler D sph g six) k sub
    (few.trans (by decide)))

omit outside in
theorem levy_gain (linked : ((H).induce (s : Set _)).Preconnected)
    (closed : Ray.Closed H s) (few : (Fives H \ s).card < 6)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (levy_colour D sph g six sub linked closed few)

end
end Sphere
end FourColor.Augment.Local.Straight
