import MettapediaFourColor.FanMiddleNative
import MettapediaFourColor.FanCapProjectionNative

/-!
# Middle repair in two supplied spherical fan geometries

The target patches are the exact local fan disks inside the two previously
supplied spherical triangulations. Exterior edges between boundary vertices
remain constraints of the outside relation. Complete edge interpretations,
ordered middle paths and cap projections consume one uniform repair theorem.

The middle relation is required to be closed and confined to proper
zero-sum words. That premise is explicit: one zero-gap source assignment
does not establish conservation for its entire exterior relation.
-/

namespace FourColor.FanMiddleNativeConsumers

open Color SimpleGraph BoundaryTriangleContractRepair

set_option maxRecDepth 32768

namespace Degree7

def embed (i : Fin 14) : Fin 16 := Fin.castLE (by decide) i
def patch : SimpleGraph (Fin 14) :=
  FacialContractTransportNative.Degree7.graph.comap embed ⊓ FanMiddleNative.Degree7.graph
instance : DecidableRel patch.Adj := by unfold patch; infer_instance

theorem native_edges : ∀ i j, FanMiddleNative.Degree7.graph.Adj i j →
    FacialContractTransportNative.Degree7.graph.Adj (embed i) (embed j) := by
  decide +kernel

theorem exact_edges : ∀ i j, patch.Adj i j ↔ FanMiddleNative.Degree7.graph.Adj i j := by
  intro i j
  change (_ ∧ _) ↔ _
  exact ⟨And.right,fun h => ⟨native_edges i j h,h⟩⟩

def cover : FanMiddleGlue.Cover patch 0 :=
  FanMiddleNative.Degree7.cover.comap patch id (fun i j h => (exact_edges i j).mp h)

theorem source_repair
    (k : Assignment FacialContractTransportNative.Degree7.graph
      (FacialContractTransport.marked 9 11))
    (zero : (FanCapProjection.middleTrace FanCapProjectionNative.Degree7.seed
      FanCapProjectionNative.Degree7.middle k.val).sum = 0)
    {P : List Color → Prop}
    (domain : ∀ et, P et → et.length = 3 ∧ (0 : Color) ∉ et ∧ et.sum = 0)
    (closed : KempeClosed P) (live : ∃ et, P et) :
    ∃ C : patch.Coloring Color,
      P (trace [C 2,C 3,C 4]) ∧ C 5 = C 2 ∧
      (∀ v i, FanMiddleNative.Degree7.capIndex v = some i →
        C v = k.val (FanCapProjectionNative.Degree7.seed.atVertex i)) := by
  let cap := FanCapProjection.project FanCapProjectionNative.Degree7.seed k
    ((FanCapProjection.zero_gap_iff _ _ _).mp zero)
  obtain ⟨C,D,property,cap_kept,middle_kept⟩ := cover.reconstruct cap domain closed live
  refine ⟨C,?_,?_,cap_kept⟩
  · have same : (fun i => C (FanMiddleNative.Degree7.middleBoundary i)) =
        (fun i => D (FanMiddleRepair.origin 0 i)) := by
      funext i
      exact middle_kept _ _ (FanMiddleNative.Degree7.middle_order i)
    have full := property
    rw [← same] at full
    exact full
  · exact (middle_kept 5 (FanMiddleRepair.origin 0 0)
      FanMiddleNative.Degree7.equal_ends).trans
      (middle_kept 2 (FanMiddleRepair.origin 0 0) (by decide +kernel)).symm

end Degree7

namespace Degree8

def embed (i : Fin 16) : Fin 18 := Fin.castLE (by decide) i
def patch : SimpleGraph (Fin 16) :=
  FacialContractTransportNative.Degree8.graph.comap embed ⊓ FanMiddleNative.Degree8.graph
instance : DecidableRel patch.Adj := by unfold patch; infer_instance

theorem native_edges : ∀ i j, FanMiddleNative.Degree8.graph.Adj i j →
    FacialContractTransportNative.Degree8.graph.Adj (embed i) (embed j) := by
  decide +kernel

theorem exact_edges : ∀ i j, patch.Adj i j ↔ FanMiddleNative.Degree8.graph.Adj i j := by
  intro i j
  change (_ ∧ _) ↔ _
  exact ⟨And.right,fun h => ⟨native_edges i j h,h⟩⟩

def cover : FanMiddleGlue.Cover patch 1 :=
  FanMiddleNative.Degree8.cover.comap patch id (fun i j h => (exact_edges i j).mp h)

theorem source_repair
    (k : Assignment FacialContractTransportNative.Degree8.graph
      (FacialContractTransport.marked 10 13))
    (zero : (FanCapProjection.middleTrace FanCapProjectionNative.Degree8.seed
      FanCapProjectionNative.Degree8.middle k.val).sum = 0)
    {P : List Color → Prop}
    (domain : ∀ et, P et → et.length = 4 ∧ (0 : Color) ∉ et ∧ et.sum = 0)
    (closed : KempeClosed P) (live : ∃ et, P et) :
    ∃ C : patch.Coloring Color,
      P (trace [C 2,C 3,C 4,C 5]) ∧ C 6 = C 2 ∧
      (∀ v i, FanMiddleNative.Degree8.capIndex v = some i →
        C v = k.val (FanCapProjectionNative.Degree8.seed.atVertex i)) := by
  let cap := FanCapProjection.project FanCapProjectionNative.Degree8.seed k
    ((FanCapProjection.zero_gap_iff _ _ _).mp zero)
  obtain ⟨C,D,property,cap_kept,middle_kept⟩ := cover.reconstruct cap domain closed live
  refine ⟨C,?_,?_,cap_kept⟩
  · have same : (fun i => C (FanMiddleNative.Degree8.middleBoundary i)) =
        (fun i => D (FanMiddleRepair.origin 1 i)) := by
      funext i
      exact middle_kept _ _ (FanMiddleNative.Degree8.middle_order i)
    have full := property
    rw [← same] at full
    exact full
  · exact (middle_kept 6 (FanMiddleRepair.origin 1 0)
      FanMiddleNative.Degree8.equal_ends).trans
      (middle_kept 2 (FanMiddleRepair.origin 1 0) (by decide +kernel)).symm

end Degree8
end FourColor.FanMiddleNativeConsumers
