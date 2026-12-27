import MettapediaFourColor.LocalPortFloodTwoContacts

/-!
# The original single gaps remove the global condition on large faces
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

variable (all : ∀ i j, G.Adj i j → ∃ f, FourColor.Augment.Local.Single G i j f)
include g six all

theorem distant_of_singles {p : Face D} (five : ShortFaces.size D.toRotationSystem p = 5)
    (far : ¬NearLarge D sph p 4) : TaitColorable G :=
  distant_five D sph g six (.inr (wheel_fields D sph g all)) five
    ((no_large_iff D sph g six).mp far)

theorem touch_of_singles {e : G.Dart} (five : ShortFaces.size D.toRotationSystem (left D e) = 5)
    (touch : ShortFaces.across D.toRotationSystem e = 5)
    (far : ¬NearLarge D sph (left D e) 3) : TaitColorable G :=
  distant_touch D sph g six (.inr (wheel_fields D sph g all)) five
    ((no_large_iff D sph g six).mp far) (e := e) rfl touch

theorem stalled_near {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (no : ¬∃ q, Better G r q) : CrownsClose D sph :=
  close_crowns D sph g six (.inr (wheel_fields D sph g all)) state no

end Flood

end
end FourColor.Augment.Local.Port.Height
