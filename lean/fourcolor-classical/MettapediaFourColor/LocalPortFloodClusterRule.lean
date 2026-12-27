import MettapediaFourColor.LocalPortFloodOrders

/-!
# Reading a short open chain on the native sphere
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


variable {k : ℕ} [NeZero k]

include sph g six low in
theorem cluster_rule (e : G.Dart) (size : ShortFaces.size D.toRotationSystem (left D e) = 5)
    (L : Layout 0 k) (ord : L.Ordered) {A : Set (Fin k)} (test : ChainTest L A)
    (play : L.Strategy A)
    (read : ∀ i : Index 0, ShortFaces.across D.toRotationSystem
      ((advance D)^[(-i).val] e) = L.width i + 4) : TaitColorable G := by
  let u := unique_edges D sph g six.1
  let d := wire D sph u e
  have geo := geometry D sph u g six
  have upper (i) : (dual D sph).degree i ≤ 6 := by
    rw [dual_degree D sph u]
    exact low i
  have hd : (dual D sph).degree d.fst = 0 + 5 := by
    rw [dual_degree D sph u]
    exact size
  have shape : ∀ i : Index 0,
      (dual D sph).degree (petal (turn D sph u) d (-i)) = L.width i + 4 := by
    intro i
    unfold petal WheelNeighborhood.neighbor d
    rw [transport,dual_degree D sph u]
    exact read i
  obtain ⟨p,_⟩ := seam_wheel geo d hd shape ord (actual D sph u g geo) upper test.test
    test.pins test.sides play (divides D sph u g geo L d hd shape ord)
  apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (p i)) sph g
  exact fun l w => p.valid (show (dual D sph).Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective w)

end Flood

end
end FourColor.Augment.Local.Port.Height
