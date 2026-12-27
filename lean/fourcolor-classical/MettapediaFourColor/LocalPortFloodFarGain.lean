import MettapediaFourColor.LocalPortFloodFarIsolated

/-!
# A single remote isolated pentagon supplies strict improvement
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
theorem distant_isolated_gain {p : Face D}
    (five : ShortFaces.size D.toRotationSystem p = 5)
    (alone : ∀ i, (dual D sph).Adj p i → ShortFaces.size D.toRotationSystem i ≠ 5)
    (near : SmallBall (dual D sph) 4 p)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) : ∃ q, Better G r q := by
  let u := unique_edges D sph g six.1
  have eq := (dual_degree D sph u p).trans five
  obtain ⟨x,l⟩ := (degree_pos_iff_exists_adj (G := dual D sph) (v := p)).mp
    (by rw [eq]; decide)
  apply gain_of_tait g state
  refine distant_isolated D sph g six space ⟨eq,?_⟩ l (near.step l) near.down
  intro i e
  have low : 5 ≤ (dual D sph).degree i := (geometry D sph u g six).minimum_degree i
  have off : (dual D sph).degree i ≠ 5 := (dual_degree D sph u i).symm ▸ alone i e
  have high := (near.step e).here
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
