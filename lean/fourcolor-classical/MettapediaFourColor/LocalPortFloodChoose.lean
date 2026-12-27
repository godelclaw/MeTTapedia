import MettapediaFourColor.LocalPortFloodDistance

/-!
# A geometric choice between two repairs near a pentagon
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open EvenWheelBoundaryReading
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

attribute [local instance] perimeterNeighbours
open FourColor.Augment.Local.Port.Wheel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (six : CubicDualInternallySixConnected G)

variable (low : ∀ i, ShortFaces.size D.toRotationSystem i ≤ 6)

include g six low in
theorem free_colour {p : Face D} (h : Isolated (dual D sph) p)
    (pair : FreeCorner (dual D sph) p) : TaitColorable G := by
  let u := unique_edges D sph g six.1
  have upper (i) : (dual D sph).degree i ≤ 6 := by
    rw [dual_degree D sph u]
    exact low i
  obtain ⟨c⟩ := free_paint D sph u g (geometry D sph u g six) upper h pair
  apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (c i)) sph g
  exact fun l w => c.valid (show (dual D sph).Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective w)

include g six low in
theorem sparse_colour {p : Face D} (h : Isolated (dual D sph) p)
    (few : ¬Crowded (dual D sph) p) : TaitColorable G := by
  apply free_colour D sph g six low h
  by_contra off
  let u := unique_edges D sph g six.1
  exact few (crowded (geometry D sph u g six) h off)

include g six low in
theorem sparse_gain {p : Face D} (h : Isolated (dual D sph) p)
    (few : ¬Crowded (dual D sph) p) {r : V → F2} {U : Finset V}
    (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (sparse_colour D sph g six low h few)

end Flood

end
end FourColor.Augment.Local.Port.Height
