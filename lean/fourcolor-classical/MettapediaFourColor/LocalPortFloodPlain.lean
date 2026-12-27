import MettapediaFourColor.LocalPortFloodChainRule

/-!
# A hexagon with exactly one pentagonal neighbour suffices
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


variable (geo : WheelGeometricDomain.Data (turn D sph uniq)) (low : ∀ i, (dual D sph).degree i ≤ 6)

include g geo low in
theorem plain_paint {p x : Face D} (size : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj p x) (wide : (dual D sph).degree x = 6)
    (clean : Plain (dual D sph) p x) : Nonempty ((dual D sph).Coloring Color) := by
  let d : (dual D sph).Dart := ⟨(x,p),link.symm⟩
  have deg : (dual D sph).degree d.fst = 6 := wide
  have profile : ∀ i : Index 1,
      (dual D sph).degree (petal (turn D sph uniq) d (-i)) = hex.width i + 4 := by
    intro i
    by_cases zero : i = 0
    · subst i; exact size
    have ne : petal (turn D sph uniq) d (-i) ≠ p := by
      intro e
      have v : -i = 0 := petal_injective (turn D sph uniq) d geo.cyclic (n := 1) deg e
      exact zero (neg_eq_zero.mp v)
    have w : hex.width i = 2 := by fin_cases i <;> first | contradiction | rfl
    have off := clean _ (petal_adjacent (turn D sph uniq) d (-i)) ne
    have sm : 5 ≤ (dual D sph).degree (petal (turn D sph uniq) d (-i)) := geo.minimum_degree _
    have hi := low (petal (turn D sph uniq) d (-i))
    rw [w]
    omega
  have pins : ∀ i ∈ east, Twin hex i := by
    unfold Twin Layout.Joined
    simp only [east,Set.mem_ofPred_eq]
    decide +kernel
  have sides : Flanks (· ∈ east) := by
    unfold Flanks Near
    simp only [east,Set.mem_ofPred_eq]
    decide +kernel
  obtain ⟨c,_⟩ := seam_wheel geo d deg profile hex_order (actual D sph uniq g geo) low
    east_test pins sides hex_east (disk D sph uniq g geo hex d deg profile hex_order).divides
  exact ⟨c⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
