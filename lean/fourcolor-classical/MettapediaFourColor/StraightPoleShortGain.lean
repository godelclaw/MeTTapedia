import MettapediaFourColor.StraightPoleShort
import MettapediaFourColor.StraightPolePairs
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Five-step separation and the remaining short faces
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
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)


open Port.Wheel Surround Port.Dual.Moment.Chamber
variable {r : V → F2} {U : Finset V}
  (six : CubicDualInternallySixConnected G)
include g six

/-- All positive summands really occur in the rotation. -/
theorem short_profiles (s : Separated H 4) (no : ¬TaitColorable G)
    {v : Face D} (m : v ∈ narrowFaces H) (h : 0 < due H v) :
    HotRim (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) v := by
  let ok := geometry D sph (unique_edges D sph g six.1) g six
  have fields := fields_from_geometry D sph g six (.inl s.clear)
  have cov := covered D sph g six fields no
  have thin := uncrowded_sparse D sph g six s.clear no
  exact due_profile ok cov thin s m
    (fun t => no (seven_colour D sph g six fields ⟨v,t⟩)) h

theorem short_colour (s : Separated H 4) (room : shortCost H < 12) :
    TaitColorable G := by
  by_contra no
  let ok := geometry D sph (unique_edges D sph g six.1) g six
  have fields := fields_from_geometry D sph g six (.inl s.clear)
  have cov := covered D sph g six fields no
  have thin := uncrowded_sparse D sph g six s.clear no
  exact no (seven_colour D sph g six fields
    (short_rule ok cov thin s room (direction_balance D sph g six)))

theorem five_short_colour (s : Separated H 4)
    (few : ((narrowFaces H).filter fun x => (H).degree x ≤ 9).card ≤ 5) : TaitColorable G :=
  short_colour D sph g six s (shortCost_small few)

theorem short_gain (state : Narrow G r U) (s : Separated H 4) (room : shortCost H < 12) :
    ∃ q, Better G r q :=
  gain_of_tait g state (short_colour D sph g six s room)

/-- In the absence of a close triple, only pairs at distance exactly five
can contribute to the obstruction. -/
theorem short_forced (initial : Residual G (FourColor.Augment.Local.around D) r U)
    (no : ¬∃ q, Better G r q) : ¬Separated H 4 ∨ 12 ≤ shortCost H := by
  by_cases s : Separated H 4
  · exact .inr (le_of_not_gt fun h => no (short_gain D sph g six initial.narrow s h))
  exact .inl s

/-- Six distinct centres are necessary. Their rims may overlap. -/
theorem six_profiles (state : Narrow G r U) (s : Separated H 4)
    (no : ¬∃ q, Better G r q) :
    ∃ X : Finset (Face D), 6 ≤ X.card ∧
      ∀ v ∈ X, v ∈ narrowFaces H ∧
        HotRim (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) v := by
  have h : ¬TaitColorable G := fun c => no (gain_of_tait g state c)
  have bound : 12 ≤ shortCost H :=
    le_of_not_gt fun t => h (short_colour D sph g six s t)
  refine ⟨_,six_due bound,fun v m => ?_⟩
  obtain ⟨u,t⟩ := Finset.mem_filter.mp m
  exact ⟨u,short_profiles D sph g six s h u t⟩

end
end Sphere
end FourColor.Augment.Local.Straight
