import MettapediaFourColor.LocalPortFloodAlign

/-!
# Supplying the adjacent hexagonal tests on the sphere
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
theorem plain_demand {p x : Face D} (size : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj p x) (wide : (dual D sph).degree x = 6)
    (clean : Plain (dual D sph) p x)
    (no : ¬Nonempty ((dual D sph).Coloring Color)) : Demand (dual D sph) p x := by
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
  exact hex_demand geo d deg profile (actual D sph uniq g geo) low
    (disk D sph uniq g geo hex d deg profile hex_order) no

include g geo low in
theorem free_paint {p : Face D} (h : Isolated (dual D sph) p) (e : FreeCorner (dual D sph) p) :
    Nonempty ((dual D sph).Coloring Color) := by
  obtain ⟨d,rfl,l,r⟩ := align geo h.1 e
  have s (i : Index 0) : (dual D sph).degree (petal (turn D sph uniq) d (-i)) = 6 :=
    h.2 _ (petal_adjacent _ _ _)
  by_contra no
  have produce {v} (c : Plain (dual D sph) d.fst v) (a : (dual D sph).Adj d.fst v) :
      Demand (dual D sph) d.fst v :=
    plain_demand D sph uniq g geo low h.1 a (h.2 _ a) c no
  exact neighbouring geo d h.1 s (disk D sph uniq g geo decagon d h.1 s decagon_order)
    low (produce l (petal_adjacent _ _ _)) (produce r (petal_adjacent _ _ _))

end Flood

end
end FourColor.Augment.Local.Port.Height
