import MettapediaFourColor.SourceJointEarAbsorption
import MettapediaFourColor.OriginalLowOddAncestry
import MettapediaFourColor.MatchedWheelOccurrence

/-!
# Joint ear deletion preserves ancestry outside a following wheel

Every retained neighbour of a deleted ear is a neighbour of the retained
core, hence a petal of any following matched wheel at that core. Outside
the whole wheel cluster, ear deletion changes no degree. Consequently
the next wheel needs original odd ancestry only where it is independently
preserved; no invariant on all intermediate odd vertices is assumed.
-/
namespace FourColor.SourceEarWheelExterior

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (selected : Finset V)
  (F : NativeEarBatch.Form R selected) (kept : core ∉ selected)
  (P : MatchedWheelOccurrence.Data (rotationPrimalGraph F.map))
  (atHub : P.hub = SourceJointEarAbsorption.marker R selected F core kept)

include atHub in
theorem original_away (v : F.Vertex) (outside : v ∉ P.cluster) : F.vertexMap v ≠ core := by
  have hub : F.vertexMap P.hub = core := by
    rw [atHub,SourceJointEarAbsorption.marker_value]
  intro equal
  have same := F.vertexInjective (equal.trans hub.symm)
  exact outside (same ▸ P.hub_mem_cluster)

variable (geometry : Geometry R) (three : ∀ v ∈ selected, degree R v = 3)
  (near : ∀ v ∈ selected, (rotationPrimalGraph R).Adj core v)

include atHub geometry three near in
theorem degree_preserved (v : F.Vertex) (outside : v ∉ P.cluster) :
    degree F.map v = degree R (F.vertexMap v) := by
  have none : selected.filter (fun u => (rotationPrimalGraph R).Adj u (F.vertexMap v)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u member
    obtain ⟨inside,edge⟩ := Finset.mem_filter.mp member
    have adjacent := SourceJointEarAbsorption.bridge R selected core geometry three near u
      inside (F.vertexMap v) (original_away R core selected F kept P atHub v outside) edge
    have next : (rotationPrimalGraph F.map).Adj P.hub v := (F.adjacency _ _).mpr (by
      rw [atHub,SourceJointEarAbsorption.marker_value]
      exact adjacent)
    obtain ⟨i,same⟩ := (P.hub_adj v).mp next
    exact outside (same ▸ P.petal_mem_cluster i)
  have balance := F.degree_balance v
  rw [none,Finset.card_empty,Nat.add_zero] at balance
  exact balance

include atHub geometry three near in
theorem graph_degree (simple : NativeSimpleCore.Simple R)
    (v : F.Vertex) (outside : v ∉ P.cluster) :
    (rotationPrimalGraph F.map).degree v = degree R (F.vertexMap v) := by
  have simpleNext := SourceJointEarAbsorption.simple R selected F simple
  have native : (rotationPrimalGraph F.map).degree v = degree F.map v := by
    convert NativeSimpleRealization.degree F.map simpleNext v using 1
    exact SimpleGraph.degree_instance_independent _ _ _
  exact native.trans (degree_preserved R core selected F kept P atHub geometry three near v outside)

variable {Y : Type} (original : SimpleGraph Y) [original.LocallyFinite]
  (A : OriginalLowOddAncestry.Data original R core)

include atHub geometry three near in
theorem odd (simple : NativeSimpleCore.Simple R) (v : F.Vertex) (outside : v ∉ P.cluster)
    (odd : Odd ((rotationPrimalGraph F.map).degree v)) :
    original.degree (A.vertex (F.vertexMap v)) = 5 ∨
      (rotationPrimalGraph F.map).degree v ≤ 3 := by
  have same := graph_degree R core selected F kept P atHub geometry three near simple v outside
  rcases A.odd (F.vertexMap v) (original_away R core selected F kept P atHub v outside)
      (same ▸ odd) with paid | low
  · exact Or.inl paid
  · exact Or.inr (same.symm ▸ low)

omit original A in
include atHub geometry three near in
theorem upper (simple : NativeSimpleCore.Simple R)
    (old : ∀ v, v ≠ core → degree R v ≤ 6) (v : F.Vertex) (outside : v ∉ P.cluster) :
    (rotationPrimalGraph F.map).degree v ≤ 6 := by
  rw [graph_degree R core selected F kept P atHub geometry three near simple v outside]
  exact old _ (original_away R core selected F kept P atHub v outside)

include atHub in
theorem readback (q : Y → V) (old : ∀ v, v ≠ core → q (A.vertex v) = v)
    (v : F.Vertex) (outside : v ∉ P.cluster) :
    (SourceJointEarAbsorption.project R selected F core kept ∘ q)
      (A.vertex (F.vertexMap v)) = v := by
  change SourceJointEarAbsorption.project R selected F core kept
    (q (A.vertex (F.vertexMap v))) = v
  rw [old _ (original_away R core selected F kept P atHub v outside)]
  exact SourceJointEarAbsorption.retained R selected F core kept v

end
end FourColor.SourceEarWheelExterior
