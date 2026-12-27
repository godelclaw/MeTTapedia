import MettapediaFourColor.LocalPortFloodAxialColour

/-!
# At most one face larger than a hexagon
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


include g six in
theorem sole_large_colour {v : Face D}
    (major : ∀ a, 7 ≤ (dual D sph).degree a → a = v)
    (high : 7 ≤ (dual D sph).degree v) : TaitColorable G := by
  by_contra no
  let u := unique_edges D sph g six.1
  have none : ¬LargePair (dual D sph) 5 := by
    rintro ⟨i,j,n,k,l,_⟩
    exact n ((major i k).trans (major j l).symm)
  obtain ⟨s,h⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 6)
    (sole_high_doubled D sph u g six major high no).1)
  have b := belt D sph g six (fields_from_geometry D sph g six (.inl (one_large major)))
    (ExceptBall.of_global major) no
  exact no (paired_direction_colour D sph g six none high
    (paired_seat (geometry D sph u g six) b high h))

def TwoLarge : Prop :=
  ∃ v w : Face D, v ≠ w ∧ 7 ≤ (dual D sph).degree v ∧ 7 ≤ (dual D sph).degree w

include g six in
theorem at_most_one_large (few : ¬TwoLarge D sph) : TaitColorable G := by
  by_cases high : ∃ v, 7 ≤ (dual D sph).degree v
  · obtain ⟨v,h⟩ := high
    apply sole_large_colour D sph g six _ h
    intro w k
    by_contra n
    exact few ⟨w,v,n,k,h⟩
  apply five_six_colour D sph g six
  intro i
  have mx : (dual D sph).degree i ≤ 6 := Nat.le_of_not_gt fun h => high ⟨i,h⟩
  rw [dual_degree D sph (unique_edges D sph g six.1)] at mx
  exact mx

end Flood

end
end FourColor.Augment.Local.Port.Height
