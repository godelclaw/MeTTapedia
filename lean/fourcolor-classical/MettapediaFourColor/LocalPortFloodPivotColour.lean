import MettapediaFourColor.LocalPortFloodPivot

/-!
# A hexagon with a pentagon between two hexagonal flanks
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
theorem pivot_colour {p v x : Face D} (five : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj p v) (near : (dual D sph).Adj p x)
    (far : v ∉ Wheel.core (dual D sph) x)
    (small : ExceptBall (dual D sph) v 3 x) (wide : (dual D sph).degree x ≠ 5)
    (sides : ∀ i, (dual D sph).Adj p i → (dual D sph).Adj x i →
      (dual D sph).degree i ≠ 5) : TaitColorable G := by
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  let d : (dual D sph).Dart := ⟨(x,p),near.symm⟩
  let y (i : Index 1) := petal (turn D sph u) d (-i)
  let a (i : Index 1) := (dual D sph).degree (y i)
  have size : (dual D sph).degree d.fst = 1 + 5 := by
    have min : 5 ≤ (dual D sph).degree x := geo.minimum_degree x
    have max := small.low (fun e => far (.inl e.symm))
    change (dual D sph).degree x = 6
    omega
  have edge (i : Index 1) : (dual D sph).Adj x (y i) := petal_adjacent (turn D sph u) d (-i)
  have low (i : Index 1) : a i = 5 ∨ a i = 6 := by
    have min : 5 ≤ a i := geo.minimum_degree (y i)
    have max : a i ≤ 6 := (small.step (edge i)).low (fun e => far (.inr (e ▸ edge i)))
    omega
  have flank (i : Index 1) (pos : (0 : Index 1) = -i + 1 ∨ -i = 0 + 1) : a i = 6 := by
    apply (low i).resolve_left
    apply sides _ _ (edge i)
    exact (petal_edge_iff (turn D sph u) d geo.cyclic (n := 1) size geo.triangular
      geo.triangle_facial 0 (-i)).mpr pos.symm
  obtain ⟨k,inst,L,ord,pins,profile⟩ :=
    pivot_six a five (flank 1 (by decide)) (flank 5 (by decide)) low
  exact anchor_colour D sph u g six fields d small link far size profile ord pins

include g six fields in
theorem isolated_anchor {p v : Face D} (five : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj p v) (ball : ExceptBall (dual D sph) v 4 p)
    (sep : ∀ i, (dual D sph).Adj p i → (dual D sph).degree i ≠ 5) :
    TaitColorable G := by
  let geo := geometry D sph (unique_edges D sph g six.1) g six
  obtain ⟨x,near,far⟩ := separated_neighbour geo (p := p) (v := v) five link
  exact pivot_colour D sph g six fields five link near far (ball.step near)
    (sep x near) (fun i a _ => sep i a)

end Flood

end
end FourColor.Augment.Local.Port.Height
