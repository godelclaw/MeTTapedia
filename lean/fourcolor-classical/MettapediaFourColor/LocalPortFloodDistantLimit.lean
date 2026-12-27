import MettapediaFourColor.LocalPortFloodDirectionBalance

/-!
# A bound on distant pentagons for separated large faces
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
theorem distant_limit (none : ¬LargePair (dual D sph) 5) (no : ¬TaitColorable G) :
    (BeyondTwo (dual D sph)).card + 12 ≤ 6 * (LargeFaces (dual D sph)).card := by
  let H := dual D sph
  have wide := (separated_belts D sph g six none no).1
  have sep : Unpaired H :=
    fun _ _ h pair => no (paired_direction_colour D sph g six none h pair)
  have size := pressure (geometry D sph (unique_edges D sph g six.1) g six)
    wide sep fun _ d l o => no (separated_one_spoke D sph g six none d l o)
  change (Fives (dual D sph)).card + (BeyondTwo (dual D sph)).card ≤
    (Directions (dual D sph)).card at size
  have balance := direction_balance D sph g six
  omega

include g six in
theorem separated_many_distant (none : ¬LargePair (dual D sph) 5)
    (many : 6 * (LargeFaces (dual D sph)).card < (BeyondTwo (dual D sph)).card + 12) :
    TaitColorable G :=
  Classical.byContradiction fun no => Nat.not_lt_of_ge (distant_limit D sph g six none no) many

include g six in
theorem two_large_distant {p : Face D} (none : ¬LargePair (dual D sph) 5)
    (two : (LargeFaces (dual D sph)).card ≤ 2)
    (five : (dual D sph).degree p = 5) (clear : SmallBall (dual D sph) 2 p) :
    TaitColorable G := by
  have pos : 0 < (BeyondTwo (dual D sph)).card :=
    Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,five⟩,clear⟩⟩
  apply separated_many_distant D sph g six none
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
