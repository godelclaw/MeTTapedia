import MettapediaFourColor.LocalPortFloodDistantFives

/-!
# Six pentagons must lie beyond any isolated large face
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
theorem six_beyond {v : Face D} (high : 7 ≤ (dual D sph).degree v)
    (ball : ExceptBall (dual D sph) v 5 v) (no : ¬TaitColorable G) :
    6 ≤ (DistantFives (dual D sph) v).card :=
  (belt D sph g six fields ball no).outside (geometry D sph (unique_edges D sph g six.1) g six)
    high (enough_fives D sph g six v high)

include g six in
theorem few_beyond {v : Face D} (high : 7 ≤ (dual D sph).degree v)
    (major : ∀ a, 7 ≤ (dual D sph).degree a → a = v)
    (few : (DistantFives (dual D sph) v).card < 6) : TaitColorable G := by
  by_contra no
  exact Nat.not_lt_of_ge (six_beyond D sph g six
    (fields_from_geometry D sph g six (.inl (one_large major))) high
    (ExceptBall.of_global major) no) few

end Flood

end
end FourColor.Augment.Local.Port.Height
