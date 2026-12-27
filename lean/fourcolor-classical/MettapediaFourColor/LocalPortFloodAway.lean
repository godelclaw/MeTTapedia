import MettapediaFourColor.LocalPortFloodIsolated

/-!
# A single pentagon away from triple junctions supplies a colouring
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

variable (low : ∀ i, ShortFaces.size D.toRotationSystem i ≤ 6)

open FourColor.Augment.Local.Port.Wheel.Partition.Rim566566 (shell)

include sph g six low in
theorem away_colour {p : Face D} (five : ShortFaces.size D.toRotationSystem p = 5)
    (away : ¬AtTriple D p) : TaitColorable G := by
  let u := unique_edges D sph g six.1
  by_cases touch : ∃ e : G.Dart, left D e = p ∧ ShortFaces.across D.toRotationSystem e = 5
  · obtain ⟨e,rfl,t⟩ := touch
    exact unclustered D sph g six low ⟨five,t⟩ away
  apply isolated_colour D sph g six low (p := p)
  refine ⟨(dual_degree D sph u p).trans five,?_⟩
  intro x e
  have sm : 5 ≤ (dual D sph).degree x := (geometry D sph u g six).minimum_degree _
  have hi : (dual D sph).degree x ≤ 6 := (dual_degree D sph u x).le.trans (low x)
  have miss : (dual D sph).degree x ≠ 5 := by
    intro f
    obtain ⟨d,rfl,rfl⟩ := e
    exact touch ⟨d,rfl,(dual_degree D sph u _).symm.trans f⟩
  omega

include sph g six low in
theorem away_gain {p : Face D} (five : ShortFaces.size D.toRotationSystem p = 5)
    (away : ¬AtTriple D p) {r : V → F2} {U : Finset V}
    (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (away_colour D sph g six low five away)

end Flood

end
end FourColor.Augment.Local.Port.Height
