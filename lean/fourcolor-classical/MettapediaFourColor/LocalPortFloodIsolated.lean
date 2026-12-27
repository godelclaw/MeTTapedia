import MettapediaFourColor.LocalPortFloodSplitTest

/-!
# Returning an opposite wheel to the original cubic sphere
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

include g six low in
theorem opposite_colour (d : (dual D sph).Dart) (degree : (dual D sph).degree d.fst = 6)
    (profile : ∀ i : Index 1, (dual D sph).degree (petal (turn D sph uniq) d (-i)) =
      shell.width i + 4) : TaitColorable G := by
  let geo := geometry D sph uniq g six
  have upper (i) : (dual D sph).degree i ≤ 6 := by
    rw [dual_degree D sph uniq]
    exact low i
  have ord := Partition.Rim566566.order
  obtain ⟨c,_⟩ := seam_wheel geo d degree profile ord (actual D sph uniq g geo) upper
    split_test split_pins split_flanks split_strategy
    (disk D sph uniq g geo shell d degree profile ord).divides
  apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (c i)) sph g
  exact fun l w => c.valid (show (dual D sph).Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective w)

include g six low in
theorem isolated_colour {p : Face D} (h : Isolated (dual D sph) p) : TaitColorable G := by
  by_cases e : Paired (dual D sph) p
  · exact paired_colour D sph g six low h e
  obtain ⟨x,l⟩ := (degree_pos_iff_exists_adj (G := dual D sph) (v := p)).mp
    (by rw [h.1]; decide)
  by_cases f : Plain (dual D sph) p x
  · exact plain_colour D sph g six low h.1 l (h.2 _ l) f
  let u := unique_edges D sph g six.1
  let d : (dual D sph).Dart := ⟨(x,p),l.symm⟩
  have hi (i) : (dual D sph).degree i ≤ 6 := by
    rw [dual_degree D sph u]
    exact low i
  exact opposite_colour D sph u g six low d (h.2 _ l)
    (opposed_profile (geometry D sph u g six) d (h.2 _ l) h e hi f)

end Flood

end
end FourColor.Augment.Local.Port.Height
