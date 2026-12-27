import MettapediaFourColor.LocalPortFloodFarTouch

/-!
# Any pentagon with a four-step neighbourhood of small faces suffices among space high vertices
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


variable (space : ¬CrowdedHigh (dual D sph))

include g six space in
theorem distant_five {p : Face D} (five : ShortFaces.size D.toRotationSystem p = 5)
    (near : SmallBall (dual D sph) 4 p) : TaitColorable G := by
  by_cases touch : ∃ e : G.Dart, left D e = p ∧ ShortFaces.across D.toRotationSystem e = 5
  · obtain ⟨e,f,h⟩ := touch
    exact distant_touch D sph g six space five near.down f h
  let u := unique_edges D sph g six.1
  have eq := (dual_degree D sph u p).trans five
  obtain ⟨x,l⟩ := (degree_pos_iff_exists_adj (G := dual D sph) (v := p)).mp
    (by rw [eq]; decide)
  refine distant_isolated D sph g six space ⟨eq,?_⟩ l (near.step l) near.down
  intro i e
  have low : 5 ≤ (dual D sph).degree i := (geometry D sph u g six).minimum_degree i
  have high := (near.step e).here
  have off : (dual D sph).degree i ≠ 5 := by
    intro m
    obtain ⟨a,rfl,rfl⟩ := e
    exact touch ⟨a,rfl,(dual_degree D sph u _).symm.trans m⟩
  omega

include g six space in
theorem distant_gain {p : Face D} (five : ShortFaces.size D.toRotationSystem p = 5)
    (near : SmallBall (dual D sph) 4 p)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (distant_five D sph g six space five near)

end Flood

end
end FourColor.Augment.Local.Port.Height
