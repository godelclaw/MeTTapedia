import MettapediaFourColor.LocalPortFloodAnchorColour

/-!
# A wheel at either of the two opposite neighbours of a pentagon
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

theorem separated_neighbour {W : Type} {H : SimpleGraph W} [H.LocallyFinite] [Finite W]
    {R : Data H} (geo : WheelGeometricDomain.Data R) {p v : W}
    (five : H.degree p = 5) (link : H.Adj p v) :
    ∃ x, H.Adj p x ∧ v ∉ Wheel.core H x := by
  let d : H.Dart := ⟨(p,v),link⟩
  let x := petal R d (2 : Index 0)
  refine ⟨x,petal_adjacent R d _,?_⟩
  rintro (eq|e)
  · have ne : (0 : Index 0) ≠ 2 := by decide
    exact ne (petal_injective R d geo.cyclic (n := 0) five eq)
  have miss : ¬((0 : Index 0) = 2 + 1 ∨ (2 : Index 0) = 0 + 1) := by decide
  exact miss ((petal_edge_iff R d geo.cyclic (n := 0) five geo.triangular
      geo.triangle_facial 2 0).mp e)

include g six fields in
theorem anchor_single {p v x : Face D}
    (five : (dual D sph).degree p = 5) (link : (dual D sph).Adj p v)
    (near : (dual D sph).Adj p x) (far : v ∉ Wheel.core (dual D sph) x)
    (small : ExceptBall (dual D sph) v 3 x)
    (other : ∀ i, (dual D sph).Adj x i → i ≠ p → (dual D sph).degree i ≠ 5) :
    TaitColorable G := by
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  let d : (dual D sph).Dart := ⟨(x,p),near.symm⟩
  have min : 5 ≤ (dual D sph).degree x := geo.minimum_degree x
  have max := small.low (fun e => far (.inl e.symm))
  have rest {n} (deg : (dual D sph).degree d.fst = n + 5)
      (i : Index n) (nonzero : i ≠ 0) :
      (dual D sph).degree (petal (turn D sph u) d (-i)) = 6 := by
    let y := petal (turn D sph u) d (-i)
    have edge : (dual D sph).Adj x y := petal_adjacent (turn D sph u) d (-i)
    have diff : y ≠ p := by
      intro e
      exact nonzero (neg_eq_zero.mp (petal_injective (turn D sph u) d geo.cyclic deg
        (show y = petal _ d (0 : Index n) from e)))
    have nt : (dual D sph).degree y ≠ 5 := other y edge diff
    have low : 5 ≤ (dual D sph).degree y := geo.minimum_degree y
    have hi : (dual D sph).degree y ≤ 6 :=
      (small.step edge).low (fun e => far (.inr (e ▸ edge)))
    change (dual D sph).degree y = 6
    omega
  by_cases f : (dual D sph).degree x = 5
  · have d5 : (dual D sph).degree d.fst = 0 + 5 := f
    refine anchor_colour D sph u g six fields d small link far d5 ?_ Rim56666.order pins_first_one
    intro i
    fin_cases i
    · exact five
    all_goals exact rest d5 _ (by decide)
  have d6 : (dual D sph).degree d.fst = 1 + 5 := show (dual D sph).degree x = 6 by omega
  refine anchor_colour D sph u g six fields d small link far d6 ?_ hex_order pins_first_hex
  intro i
  fin_cases i
  · exact five
  all_goals exact rest d6 _ (by decide)

end Flood

end
end FourColor.Augment.Local.Port.Height
