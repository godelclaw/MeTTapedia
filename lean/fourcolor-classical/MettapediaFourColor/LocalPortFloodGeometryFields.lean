import MettapediaFourColor.LocalPortFloodExceptWalk

/-!
# Native applications without any prescribed exterior colouring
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


include g six in
theorem fields_from_geometry (space : Startable (dual D sph)) : WheelFields (dual D sph) := by
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  exact space.fields geo (actual D sph u g geo)

include g six in
theorem large_neighbour {p v : Face D} (five : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj p v) (ball : ExceptBall (dual D sph) v 4 p)
    (sep : ∀ i, (dual D sph).Adj p i → (dual D sph).degree i ≠ 5)
    (e : ¬ Paired (dual D sph) p) (space : ¬CrowdedHigh (dual D sph)) :
    TaitColorable G :=
  anchor_lonely D sph g six (fields_from_geometry D sph g six (.inl space))
    five link ball sep e

include g six in
theorem one_large_neighbour {p v : Face D} (five : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj p v) (major : ∀ a, 7 ≤ (dual D sph).degree a → a = v)
    (sep : ∀ i, (dual D sph).Adj p i → (dual D sph).degree i ≠ 5)
    (e : ¬ Paired (dual D sph) p) : TaitColorable G :=
  large_neighbour D sph g six five link (ExceptBall.of_global major) sep e
    (one_large major)

include g six in
theorem large_beyond {p v x : Face D}
    (five : (dual D sph).degree p = 5) (link : (dual D sph).Adj p v)
    (near : (dual D sph).Adj p x) (far : v ∉ Wheel.core (dual D sph) x)
    (ball : ExceptBall (dual D sph) v 3 x)
    (other : ∀ i, (dual D sph).Adj x i → i ≠ p → (dual D sph).degree i ≠ 5)
    (space : ¬CrowdedHigh (dual D sph)) : TaitColorable G :=
  anchor_single D sph g six (fields_from_geometry D sph g six (.inl space))
    five link near far ball other

end Flood

end
end FourColor.Augment.Local.Port.Height
