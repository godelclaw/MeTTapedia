import MettapediaFourColor.LocalPortFloodDistant

/-!
# A native repair with no bound on the size or number of remote high faces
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


variable (space : ¬CrowdedHigh (dual D sph))

include g six space in
theorem distant_colour {n k : ℕ} [NeZero k] {L : Layout n k} {A : Set (Fin k)}
    (d : (dual D sph).Dart) (small : SmallBall (dual D sph) 3 d.fst)
    (hd : (dual D sph).degree d.fst = n + 5)
    (shape : ∀ i : Index n, (dual D sph).degree (petal (turn D sph uniq) d (-i)) = L.width i + 4)
    (ord : L.Ordered) (test : Test L A) (pins : ∀ i ∈ A, Twin L i)
    (sides : Flanks (· ∈ A)) (solve : L.Strategy A) : TaitColorable G := by
  let geo := geometry D sph uniq g six
  obtain ⟨p,_⟩ := distant_wheel geo d hd shape ord (actual D sph uniq g geo)
    space small test pins sides solve (disk D sph uniq g geo L d hd shape ord).divides
  apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (p i)) sph g
  exact fun l w => p.valid (show (dual D sph).Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective w)

end Flood

end
end FourColor.Augment.Local.Port.Height
