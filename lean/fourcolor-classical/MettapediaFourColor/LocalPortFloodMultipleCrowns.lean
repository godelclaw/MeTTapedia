import MettapediaFourColor.LocalPortFloodSevenTouch

/-!
# A stalled wheel needs a face of size eight or two distinct large faces beyond the rim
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



variable (all : ∀ i j, G.Adj i j → ∃ f, FourColor.Augment.Local.Single G i j f)

variable (count : 20 ≤ Fintype.card V)

include g six all count in
theorem single_seven_touch {e : G.Dart} (five : ShortFaces.size D.toRotationSystem (left D e) = 5)
    (touch : ShortFaces.across D.toRotationSystem e = 5)
    (low : ¬NearLarge D sph (left D e) 2)
    (one : ¬Multiple (dual D sph) (left D e)) : TaitColorable G := by
  by_contra no
  exact no (seven_touch D sph g six (wheel_fields D sph g all) five
    ((no_large_iff D sph g six).mp low) one
    (Moment.Chamber.LowFaces.clear_of_failure sph g six count all no) (e := e) rfl touch)

include g six all in
theorem single_seven_hex {p x : Face D} (iso : Isolated (dual D sph) p)
    (near : (dual D sph).Adj p x) (low : ¬NearLarge D sph p 3)
    (one : ¬Multiple (dual D sph) x) : TaitColorable G := by
  have f := wheel_fields D sph g all
  have center := (no_large_iff D sph g six).mp low
  exact seven_isolated D sph g six f iso near one center

def CrownsMultiple : Prop :=
  ∀ p : Face D, ShortFaces.size D.toRotationSystem p = 5 →
    (NearLarge D sph p 2 ∨ Isolated (dual D sph) p ∨ Multiple (dual D sph) p) ∧
    (NearLarge D sph p 3 ∨ Isolated (dual D sph) p ∧ ¬Paired (dual D sph) p ∧
      ∀ x, (dual D sph).Adj p x → Multiple (dual D sph) x)

include g six all count in
theorem multiple_crowns {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (no : ¬∃ q, Better G r q) : CrownsMultiple D sph := by
  intro p five
  have fail (c : TaitColorable G) := no (gain_of_tait g state c)
  let u := unique_edges D sph g six.1
  constructor
  · by_cases hi : NearLarge D sph p 2
    · exact .inl hi
    refine .inr (or_iff_not_imp_right.mpr fun single => ?_)
    refine ⟨(dual_degree D sph u _).trans five,?_⟩
    intro i e
    have low : 5 ≤ (dual D sph).degree i := (geometry D sph u g six).minimum_degree i
    have high := (((no_large_iff D sph g six).mp hi).step e).here
    have off : (dual D sph).degree i ≠ 5 := by
      intro m
      obtain ⟨a,rfl,rfl⟩ := e
      exact fail (single_seven_touch D sph g six all count (e := a) five
        ((dual_degree D sph u _).symm.trans m) hi single)
    omega
  by_cases hi : NearLarge D sph p 3
  · exact .inl hi
  obtain ⟨iso,_⟩ := (stalled_near D sph g six all state no p five).resolve_left hi
  refine .inr ⟨iso,?_,?_⟩
  · exact fun m => fail (distant_pair D sph g six (.inr (wheel_fields D sph g all))
      ((no_large_iff D sph g six).mp hi) iso m)
  intro x e
  exact Classical.byContradiction fun h => fail (single_seven_hex D sph g six all iso e hi h)

end Flood

end
end FourColor.Augment.Local.Port.Height
