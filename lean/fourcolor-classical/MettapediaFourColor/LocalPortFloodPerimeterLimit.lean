import MettapediaFourColor.LocalPortFloodFlankColour

/-!
# Consequences of the seam repair for separated large faces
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
theorem distant_all (none : ¬LargePair (dual D sph) 5) (no : ¬TaitColorable G) :
    BeyondTwo (dual D sph) = Fives (dual D sph) := by
  apply Finset.filter_true_of_mem
  intro p h
  by_contra close
  exact no (separated_near D sph g six none (Finset.mem_filter.mp h).2 close)

include g six in
theorem perimeter_limit (none : ¬LargePair (dual D sph) 5) (no : ¬TaitColorable G) :
    (Directions (dual D sph)).card + 24 ≤ 12 * (LargeFaces (dual D sph)).card := by
  have cap := distant_limit D sph g six none no
  rw [distant_all D sph g six none no] at cap
  have count := direction_balance D sph g six
  omega

include g six in
theorem separated_perimeter (none : ¬LargePair (dual D sph) 5)
    (long : 12 * (LargeFaces (dual D sph)).card < (Directions (dual D sph)).card + 24) :
    TaitColorable G :=
  Classical.byContradiction fun no => Nat.not_lt_of_ge (perimeter_limit D sph g six none no) long

include g six in
theorem separated_four (none : ¬LargePair (dual D sph) 5)
    (few : (LargeFaces (dual D sph)).card ≤ 4) : TaitColorable G := by
  apply separated_perimeter D sph g six none
  let H := dual D sph
  have cost : 7 * (LargeFaces H).card ≤ (Directions H).card := by
    rw [Directions,Finset.card_sigma,mul_comm,← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i m
    rw [card_neighborFinset_eq_degree]
    exact (Finset.mem_filter.mp m).2
  change 7 * (LargeFaces (dual D sph)).card ≤ (Directions (dual D sph)).card at cost
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
