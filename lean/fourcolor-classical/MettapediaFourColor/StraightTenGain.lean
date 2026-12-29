import MettapediaFourColor.LocalPortTenPacking
import MettapediaFourColor.StraightVacancyGain

/-!
# Unreachable sites in a spherical region

Use one starting field throughout. Every missed site forces
a two-colour path around it and ten boundary choices at each
of its neighbours in the region. All those neighbours are sixes.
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

theorem missed_gain {s : Finset (Face D)}
    (low : Pentads.Low H s) (out : OneOutside H s)
    (conn : ((H).induce (↑s : Set (Face D))).Preconnected)
    (pent : ∃ v ∈ s, (H).degree v = 5)
    {p} (ok : Vertex.Proper (Moment.erase H (· ∈ s)) p)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) :
    (∃ z, Better G r z) ∨
    (let m := missed H s p
     let T := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
     4 * m.card + (m.filter (fun y => (H).degree y = 6)).card ≤ (visitedSix H s p).card ∧
     5 * m.card ≤ s.card ∧
     (∀ y ∈ m, ∀ u ∈ m, y ≠ u →
       ¬(H).Adj y u ∧ ∀ x ∈ s, (H).Adj x y → ¬(H).Adj x u) ∧
     (∀ y ∈ m, ∀ x ∈ s, (H).Adj x y → Pentads.Flank T s p x y)) := by
  by_cases b : Finishes H s p
  · obtain ⟨_,_,h⟩ := b
    exact .inl (from_colour D sph g state h)
  let shared := unique_edges D sph g six.1
  have atlas := basic_atlas D sph shared g (geometry D sph shared g six)
  have v := out.visits low conn pent atlas ok
  have k := v.packing low out atlas
  refine .inr ⟨k.1,k.2,?_,?_⟩
  · intro y my u mu ne
    obtain ⟨hy,a⟩ := Finset.mem_filter.mp my
    obtain ⟨hu,c⟩ := Finset.mem_filter.mp mu
    exact v.spacing low atlas hy hu ne a c
  intro y my x mx e
  obtain ⟨hy,a⟩ := Finset.mem_filter.mp my
  exact v.flank low atlas mx hy e a

end
end Sphere
end FourColor.Augment.Local.Straight
