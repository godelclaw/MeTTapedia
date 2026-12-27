import MettapediaFourColor.LocalPortFloodLargePair

/-!
# Localize every pentagon pair and bound the number near an isolated large face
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


def CrownsRays : Prop :=
  (∀ v, 7 ≤ (dual D sph).degree v → ExceptBall (dual D sph) v 5 v →
    6 ≤ (DistantFives (dual D sph) v).card) ∧
  (∀ p q, (dual D sph).degree p = 5 → (dual D sph).Adj p q → (dual D sph).degree q = 5 →
    LargeFork (dual D sph) p)

include g six fields in
theorem rays_crowns (no : ¬TaitColorable G) : CrownsRays D sph :=
  ⟨fun _ h b => six_beyond D sph g six fields h b no,
   fun _ _ f e t => fork_of_touch D sph g six fields f e t no⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
