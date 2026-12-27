import MettapediaFourColor.LocalPortFloodPivotColour

/-!
# The exterior and the repair can both be supplied by geometry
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
theorem large_pivot {p v x : Face D} (five : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj p v) (near : (dual D sph).Adj p x)
    (far : v ∉ Wheel.core (dual D sph) x)
    (small : ExceptBall (dual D sph) v 3 x) (wide : (dual D sph).degree x ≠ 5)
    (sides : ∀ i, (dual D sph).Adj p i → (dual D sph).Adj x i →
      (dual D sph).degree i ≠ 5) (space : ¬CrowdedHigh (dual D sph)) :
    TaitColorable G :=
  pivot_colour D sph g six (fields_from_geometry D sph g six (.inl space))
    five link near far small wide sides

include g six in
theorem isolated_large_neighbour {p v : Face D} (five : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj p v) (ball : ExceptBall (dual D sph) v 4 p)
    (sep : ∀ i, (dual D sph).Adj p i → (dual D sph).degree i ≠ 5)
    (space : ¬CrowdedHigh (dual D sph)) : TaitColorable G :=
  isolated_anchor D sph g six (fields_from_geometry D sph g six (.inl space))
    five link ball sep

include g six in
theorem sole_high {p v : Face D} (five : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj p v) (major : ∀ a, 7 ≤ (dual D sph).degree a → a = v)
    (sep : ∀ i, (dual D sph).Adj p i → (dual D sph).degree i ≠ 5) : TaitColorable G :=
  isolated_large_neighbour D sph g six five link (ExceptBall.of_global major)
    sep (one_large major)

end Flood

end
end FourColor.Augment.Local.Port.Height
