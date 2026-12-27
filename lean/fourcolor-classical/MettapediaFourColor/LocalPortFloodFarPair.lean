import MettapediaFourColor.LocalPortFloodOnePass

/-!
# A second pentagon across two hexagons in a short neighbourhood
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
theorem distant_pair {p : Face D} (small : SmallBall (dual D sph) 3 p) (h : Isolated (dual D sph) p)
    (pair : Paired (dual D sph) p) : TaitColorable G := by
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  obtain ⟨a,l⟩ := (degree_pos_iff_exists_adj (G := dual D sph) (v := p)).mp
    (by rw [h.1]; decide)
  let d : (dual D sph).Dart := ⟨(p,a),l⟩
  have s (i : Index 0) : (dual D sph).degree (petal (turn D sph u) d (-i)) = 6 :=
    h.2 _ (petal_adjacent (turn D sph u) d (-i))
  obtain ⟨x,ev,five⟩ := seam_site geo d h.1 s pair
  obtain ⟨c,_⟩ := distant_seam geo d h.1 s (actual D sph u g geo) space small
    (disk D sph u g geo decagon d h.1 s decagon_order).divides x ev five.le
  apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (c i)) sph g
  exact fun l w => c.valid (show (dual D sph).Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective w)

end Flood

end
end FourColor.Augment.Local.Port.Height
