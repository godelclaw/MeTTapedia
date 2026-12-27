import MettapediaFourColor.LocalPortFloodDoubledPositions

/-!
# The two orientations force six shared positions each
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
theorem sole_high_doubled {v : Face D}
    (major : ∀ a, 7 ≤ (dual D sph).degree a → a = v)
    (high : 7 ≤ (dual D sph).degree v) (no : ¬TaitColorable G) :
    6 ≤ (DoubledPositions (dual D sph) v (Seat (turn D sph uniq) v)).card ∧
    6 ≤ (DoubledPositions (dual D sph) v (BackSeat (turn D sph uniq) v)).card := by
  let geo := geometry D sph uniq g six
  have b := belt D sph g six (fields_from_geometry D sph g six (.inl (one_large major)))
    (ExceptBall.of_global major) no
  have single : ¬LargePair (dual D sph) 5 := by
    rintro ⟨i,j,n,k,l,_⟩
    exact n ((major i k).trans (major j l).symm)
  have f := Belt.accounted geo b high major
    (fun p h near => no (separated_distant D sph g six single h near))
  exact Accounted.doubled geo b f (enough_fives D sph g six v high)

include g six in
theorem sole_high_either_flank {v : Face D}
    (major : ∀ a, 7 ≤ (dual D sph).degree a → a = v)
    (high : 7 ≤ (dual D sph).degree v) (no : ¬TaitColorable G) :
    12 ≤ (dual D sph).degree v +
      (DoubledPositions (dual D sph) v (Seat (turn D sph uniq) v) ∩
       DoubledPositions (dual D sph) v (BackSeat (turn D sph uniq) v)).card := by
  classical
  let A := DoubledPositions (dual D sph) v (Seat (turn D sph uniq) v)
  let B := DoubledPositions (dual D sph) v (BackSeat (turn D sph uniq) v)
  have mx : (A ∪ B).card ≤ (dual D sph).degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have count : 6 ≤ A.card ∧ 6 ≤ B.card := sole_high_doubled D sph uniq g six major high no
  have total := Finset.card_union_add_card_inter A B
  change 12 ≤ (dual D sph).degree v + (A ∩ B).card
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
