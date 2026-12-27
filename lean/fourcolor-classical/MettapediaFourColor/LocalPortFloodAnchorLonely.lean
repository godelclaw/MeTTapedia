import MettapediaFourColor.LocalPortFloodAnchorSingle

/-!
# A lone large neighbour of a separated pentagon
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
theorem anchor_lonely {p v : Face D} (five : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj p v) (ball : ExceptBall (dual D sph) v 4 p)
    (sep : ∀ i, (dual D sph).Adj p i → (dual D sph).degree i ≠ 5)
    (e : ¬ Paired (dual D sph) p) : TaitColorable G := by
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  obtain ⟨x,near,far⟩ := separated_neighbour geo (p := p) (v := v) five link
  have small := ball.step near
  let d : (dual D sph).Dart := ⟨(x,p),near.symm⟩
  let y (i : Index 1) := petal (turn D sph u) d (-i)
  have size : (dual D sph).degree d.fst = 1 + 5 := by
    have min : 5 ≤ (dual D sph).degree x := geo.minimum_degree x
    have max := small.low (fun e => far (.inl e.symm))
    have nt := sep _ near
    change (dual D sph).degree x = 6
    omega
  have zero : (dual D sph).degree (y 0) = 5 := five
  have away (i : Index 1) (f : (dual D sph).degree (y i) ≠ 5) :
      (dual D sph).degree (y i) = 6 := by
    have low : 5 ≤ (dual D sph).degree (y i) := geo.minimum_degree (y i)
    have hi : (dual D sph).degree (y i) ≤ 6 :=
      (small.step (petal_adjacent (turn D sph u) d (-i))).low (by
        intro eq
        apply far
        right
        rw [← eq]
        exact petal_adjacent (turn D sph u) d (-i))
    omega
  have other (i : Index 1) (n : i ≠ 0) (m : i ≠ 3) : (dual D sph).degree (y i) = 6 :=
    away i (fun s => (separated_opposite geo d size sep e (i := i) s).elim n m)
  by_cases opposite : (dual D sph).degree (y 3) = 5
  · refine anchor_colour D sph u g six fields d small link far size ?_ Partition.Rim566566.order
      pins_first_split
    intro i
    fin_cases i
    · exact zero
    · exact other 1 (by decide) (by decide)
    · exact other 2 (by decide) (by decide)
    · exact opposite
    · exact other 4 (by decide) (by decide)
    exact other 5 (by decide) (by decide)
  refine anchor_colour D sph u g six fields d small link far size ?_ hex_order pins_first_hex
  intro i
  fin_cases i
  · exact zero
  · exact other 1 (by decide) (by decide)
  · exact other 2 (by decide) (by decide)
  · exact away 3 opposite
  · exact other 4 (by decide) (by decide)
  exact other 5 (by decide) (by decide)

end Flood

end
end FourColor.Augment.Local.Port.Height
