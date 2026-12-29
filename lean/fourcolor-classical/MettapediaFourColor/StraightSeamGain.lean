import MettapediaFourColor.LocalPortSeamTravel
import MettapediaFourColor.StraightTenGain
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Shared transport on actual spherical maps

Every pentagon whose whole star belongs to a low region can be the
last vacancy. In the absence of an improvement, each edge incident to
such a pentagon can carry the only conflict. The starting field is fixed.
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
open BareRim Pentads

include g geo in
theorem star_cuts : StarCuts geo :=
  fun d f l => Port.Height.Flood.divides D sph uniq g geo decagon d f l decagon_order

variable (six : CubicDualInternallySixConnected G)
include g six

theorem star_transport {s : Finset (Face D)}
    {p} (ok : Vertex.Proper (Moment.erase H (· ∈ s)) p) :
    ∃ t q, Best H s p t q ∧
      (∀ x ∈ t, ∀ y ∈ t, (rails H s).Reachable x y → x = y) ∧
      ∀ f : Face D → Face D, (∀ x ∈ t, (rails H s).Reachable x (f x)) →
        Set.InjOn f (↑t : Set (Face D)) ∧ ∃ r, Vertex.Route (Moment.erase H (· ∈ s)) q r ∧
          Best H s p (t.image f) r := by
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  have data := basic_atlas D sph shared g a
  have cuts := star_cuts D sph shared g a
  obtain ⟨t,q,b⟩ := Pentads.best ok
  exact ⟨t,q,b,fun _ mx _ my => b.rail_separation data cuts mx my,b.transport data cuts⟩

theorem star_interior {s : Finset (Face D)}
    (low : Pentads.Low H s) (out : OneOutside H s)
    (conn : ((H).induce (↑s : Set (Face D))).Preconnected)
    {p} (ok : Vertex.Proper (Moment.erase H (· ∈ s)) p)
    {x} (mx : x ∈ s) (five : (H).degree x = 5)
    (inside : ∀ i, (H).Adj x i → i ∈ s) :
    Arrives H s p x := by
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  exact out.interior low conn (basic_atlas D sph shared g a)
    (star_cuts D sph shared g a) ok mx five inside

theorem star_gain {s : Finset (Face D)}
    (low : Pentads.Low H s) (out : OneOutside H s)
    (conn : ((H).induce (↑s : Set (Face D))).Preconnected)
    {p} (ok : Vertex.Proper (Moment.erase H (· ∈ s)) p)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) :
    (∃ z, Better G r z) ∨
    ((∀ x ∈ missed H s p, (H).degree x = 5 → ∃! y, (H).Adj x y ∧ y ∉ s) ∧
     ∀ x ∈ s, (H).degree x = 5 → (∀ i, (H).Adj x i → i ∈ s) →
       ∀ y, (H).Adj x y → Available H s p x y) := by
  by_cases b : Finishes H s p
  · obtain ⟨_,_,h⟩ := b
    exact .inl (from_colour D sph g state h)
  let shared := unique_edges D sph g six.1
  have data := basic_atlas D sph shared g (geometry D sph shared g six)
  right
  constructor
  · intro x m five
    obtain ⟨mx,no⟩ := Finset.mem_filter.mp m
    have e : ∃ y, (H).Adj x y ∧ y ∉ s := by
      by_contra! h
      exact no (star_interior D sph g six low out conn ok mx five h)
    obtain ⟨j,a,k⟩ := e
    exact ⟨j,⟨a,k⟩,fun i z => out _ mx _ z.1 z.2 _ a k⟩
  intro x mx five inside
  obtain ⟨q,e,v⟩ := star_interior D sph g six low out conn ok mx five inside
  exact (openings_at data mx e v b).1 five

end
end Sphere
end FourColor.Augment.Local.Straight
