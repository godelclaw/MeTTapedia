import MettapediaFourColor.LocalPortVacancyRegion
import MettapediaFourColor.StraightPentagonTravel

/-!
# Delivering openings from a single class in the spherical dual

Every admissible exterior gives either strict improvement of the
actual signed matching or the following family of edge conflicts.
Within the family one can choose a target after the initial field.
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


open Surround Port.Wheel Surround.EndCount

variable (six : CubicDualInternallySixConnected G)
include g six

open BareRim Pentads

theorem region_restore {s : Finset (Face D)}
    (low : Pentads.Low H s) (out : OneOutside H s)
    (conn : ((H).induce (↑s : Set (Face D))).Preconnected)
    (pent : ∃ v ∈ s, (H).degree v = 5)
    {p} (ok : Vertex.Proper (Moment.erase H (· ∈ s)) p) :
    ∃ t q, Best H s p t q ∧ t.card ≤ 1 ∧
      ∀ a ∈ s, ∀ b ∈ s, (H).Adj a b →
        (∃ u ⊆ ({a,b} : Finset (Face D)), ∃ r, Vertex.Route (Moment.erase H (· ∈ s)) q r ∧
          Best H s p u r) ∧
        ((H).degree a = 5 → ∃ r, Vertex.Route (Moment.erase H (· ∈ s)) q r ∧
          Vertex.Proper (Moment.erase H (· ∈ ({b} : Finset (Face D)))) r) := by
  let shared := unique_edges D sph g six.1
  have atlas := basic_atlas D sph shared g (geometry D sph shared g six)
  exact out.region low conn pent atlas ok

theorem region_gain {s : Finset (Face D)}
    (low : Pentads.Low H s) (out : OneOutside H s)
    (conn : ((H).induce (↑s : Set (Face D))).Preconnected)
    {p} (ok : Vertex.Proper (Moment.erase H (· ∈ s)) p)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) :
    (∃ z, Better G r z) ∨ Active H s p := by
  by_cases b : Finishes H s p
  · obtain ⟨_,_,h⟩ := b
    exact .inl (from_colour D sph g state h)
  let shared := unique_edges D sph g six.1
  have atlas := basic_atlas D sph shared g (geometry D sph shared g six)
  exact .inr (out.active low conn atlas ok b)

theorem region_joint {s : Finset (Face D)}
    {p} (ok : Vertex.Proper (Moment.erase H (· ∈ s)) p) :
    ∃ t q, Best H s p t q ∧
      ∀ a : Face D → Finset (Face D), (∀ i ∈ t, Pull H s (a i) i) →
      ∃ f : Face D → Face D, Set.InjOn f (↑t : Set (Face D)) ∧ (∀ i ∈ t, f i ∈ a i) ∧
      ∃ r, Vertex.Route (Moment.erase H (· ∈ s)) q r ∧ Best H s p (t.image f) r := by
  let shared := unique_edges D sph g six.1
  have atlas := basic_atlas D sph shared g (geometry D sph shared g six)
  obtain ⟨_,_,b⟩ := Pentads.best ok
  exact ⟨_,_,b,b.joint atlas⟩

end
end Sphere
end FourColor.Augment.Local.Straight
