import MettapediaFourColor.StraightBareGain
import MettapediaFourColor.StraightPoleReturnGain
import MettapediaFourColor.LocalPortFivePrice

/-!
# Restoring pentagons in the actual spherical dual

The full vertex count, all local capacities and every weighted bound
apply to the same field reached by genuine component exchanges.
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

theorem restore_bounds {s t : Finset (Face D)} {p q}
    (b : Best H s p t q) (five : ∀ x ∈ s, (H).degree x = 5) (sep : Separate H s) :
    12 * (t.card + 1) + (evenSites H).card ≤ 3 * Fintype.card (Face D) ∧
    (∀ x y, x ∈ t → y ∈ t → ∀ h, (H).Adj h x → (H).Adj h y → (H).degree h ≤ 6 → x = y) ∧
    ∀ (a : Finset (Face D)) (w : Face D → ℕ) (r : ℕ),
      (∀ x ∈ t, r ≤ ∑ h ∈ a, if (H).Adj h x then w h else 0) →
      r * t.card ≤ ∑ h ∈ a, Pentads.capacity H h * w h := by
  let shared := unique_edges D sph g six.1
  have atlas := basic_atlas D sph shared g (geometry D sph shared g six)
  exact ⟨b.global atlas five sep (dual_size D sph g six),
    fun _ _ hx hy _ e f => b.separated_low atlas five sep hx hy e f,
    fun a w _ => b.price atlas five sep a w⟩

theorem simultaneous {s : Finset (Face D)} (five : ∀ x ∈ s, (H).degree x = 5)
    (sep : Separate H s) {p : Face D → Ink} (ok : Vertex.Proper (Moment.erase H (· ∈ s)) p)
    (a : Finset (Face D)) (low : ∀ h ∈ a, (H).degree h ≤ 6)
    (cover : ∀ x ∈ s, ∃ h ∈ a, (H).Adj h x) :
    ∃ t q, Best H s p t q ∧ t.card ≤ a.card ∧ s.card ≤ (s \ t).card + a.card ∧
      12 * (t.card + 1) + (evenSites H).card ≤ 3 * Fintype.card (Face D) := by
  let shared := unique_edges D sph g six.1
  have atlas := basic_atlas D sph shared g (geometry D sph shared g six)
  obtain ⟨t,q,b,u,v⟩ := restore_near atlas five sep a low cover ok
  exact ⟨t,q,b,u,v,(restore_bounds D sph g six b five sep).1⟩

end
end Sphere
end FourColor.Augment.Local.Straight
