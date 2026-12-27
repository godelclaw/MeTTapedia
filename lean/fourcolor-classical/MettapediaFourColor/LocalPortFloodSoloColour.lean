import MettapediaFourColor.LocalPortFloodMultiple
import MettapediaFourColor.LocalPortFloodFarIsolated

/-!
# Native colouring with one possible seven beyond the rim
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


variable (fields : WheelFields (dual D sph))

include g six fields in
theorem solo_colour {n k : ℕ} [NeZero k] {L : Layout n k}
    (d : (dual D sph).Dart) (small : SmallBall (dual D sph) 2 d.fst)
    (one : ¬Multiple (dual D sph) d.fst)
    (hd : (dual D sph).degree d.fst = n + 5)
    (shape : ∀ i : Index n, (dual D sph).degree (petal (turn D sph uniq) d (-i)) = L.width i + 4)
    (ord : L.Ordered) (options : Alternatives L) : TaitColorable G := by
  let geo := geometry D sph uniq g six
  obtain ⟨v,solo⟩ := only_seven geo d hd shape ord small one
  obtain ⟨p,_⟩ := solo_wheel geo d hd shape ord (actual D sph uniq g geo)
    fields small solo options (disk D sph uniq g geo L d hd shape ord).divides
  apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (p i)) sph g
  exact fun l w => p.valid (show (dual D sph).Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective w)

end Flood

end
end FourColor.Augment.Local.Port.Height
