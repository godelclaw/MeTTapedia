import MettapediaFourColor.LocalPortFloodLightColour

/-!
# Only the opposite pentagon can remain across a hexagon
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


variable (space : Startable (dual D sph))

include g six space in
theorem light_isolated {p : Face D} (h : Isolated (dual D sph) p)
    {x} (near : (dual D sph).Adj p x) (small : Light (dual D sph) x)
    (centre : SmallBall (dual D sph) 3 p) : TaitColorable G := by
  by_cases e : Paired (dual D sph) p
  · exact distant_pair D sph g six space centre h e
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  let d : (dual D sph).Dart := ⟨(x,p),near.symm⟩
  let y (i : Index 1) := petal (turn D sph u) d (-i)
  have size : (dual D sph).degree d.fst = 1 + 5 := h.2 _ near
  have zero : (dual D sph).degree (y 0) = 5 := h.1
  have away (i : Index 1) (f : (dual D sph).degree (y i) ≠ 5) :
      (dual D sph).degree (y i) = 6 := by
    have low : 5 ≤ (dual D sph).degree (y i) := geo.minimum_degree (y i)
    have hi : (dual D sph).degree (y i) ≤ 6 :=
      (small.low.step (petal_adjacent (turn D sph u) d (-i))).here
    omega
  have other (i : Index 1) (n : i ≠ 0) (m : i ≠ 3) : (dual D sph).degree (y i) = 6 :=
    away i (fun s => (only_opposite geo d size h e (i := i) s).elim n m)
  by_cases opposite : (dual D sph).degree (y 3) = 5
  · refine light_colour D sph u g six space d small size ?_ Partition.Rim566566.order
      split_test split_pins split_flanks split_strategy
    intro i
    fin_cases i
    · exact zero
    · exact other 1 (by decide) (by decide)
    · exact other 2 (by decide) (by decide)
    · exact opposite
    · exact other 4 (by decide) (by decide)
    exact other 5 (by decide) (by decide)
  refine light_colour D sph u g six space d small size ?_ hex_order east_test ?_ ?_ hex_east
  · intro i
    fin_cases i
    · exact zero
    · exact other 1 (by decide) (by decide)
    · exact other 2 (by decide) (by decide)
    · exact away 3 opposite
    · exact other 4 (by decide) (by decide)
    exact other 5 (by decide) (by decide)
  · unfold Twin Layout.Joined
    simp only [east,Set.mem_ofPred_eq]
    decide +kernel
  unfold Flanks Near
  simp only [east,Set.mem_ofPred_eq]
  decide +kernel

include g six space in
theorem distant_isolated {p : Face D} (h : Isolated (dual D sph) p)
    {x} (near : (dual D sph).Adj p x) (small : SmallBall (dual D sph) 3 x)
    (centre : SmallBall (dual D sph) 3 p) : TaitColorable G :=
  light_isolated D sph g six space h near (.inl small) centre

end Flood

end
end FourColor.Augment.Local.Port.Height
