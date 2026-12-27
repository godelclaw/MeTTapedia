import MettapediaFourColor.LocalPortFloodTait

/-!
# Strict improvement in the residual domain for the two wheel profiles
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

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (turn D sph uniq)) (d : (dual D sph).Dart)
  (low : ∀ i, (dual D sph).degree i ≤ 6)
  (hd : (dual D sph).degree d.fst = 5)
  {r : V → F2} {U : Finset V}

include g geo low hd

theorem single_gain (st : (dual D sph).degree d.snd = 5)
    (rest : ∀ i, (dual D sph).Adj d.fst i → i ≠ d.snd → (dual D sph).degree i ≠ 5)
    (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (one_five D sph uniq g geo d low hd st rest)

theorem triple_gain
    (t : ∀ i : Index 0, (dual D sph).degree (petal (turn D sph uniq) d (-i)) =
      if i.val ≤ 2 then 5 else 6)
    (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (three_fives D sph uniq g geo d low hd t)

end Flood

end
end FourColor.Augment.Local.Port.Height
