import MettapediaFourColor.AdjacentTipFanOccurrence
import MettapediaFourColor.SingleClusterFacialNormalization

/-!
# Only tips and free attachments lose open-fan incidences

Every exterior digon comes from a source triangle with two cluster
vertices. Rigid independence forces one of these to be an active petal.
Its complete attachment contract identifies the exterior vertex as a
retained tip or a free attachment. All other exterior degrees survive
facial normalization unchanged.
-/
namespace FourColor.AdjacentTipFanDigons

open SimpleGraph PairedFanReconstruction AdjacentTipFanOccurrence
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} {G : SimpleGraph V} (P : AdjacentTipFanOccurrence.Data G)

private theorem petal_outside (p : Petal P.pairs) (v : V)
    (edge : G.Adj (P.petal p) v) (outside : v ∉ P.cluster) :
    v = P.start ∨ v = P.finish ∨ ∃ i, v = P.free i := by
  have away : v ≠ P.hub := fun same => outside (same ▸ P.hub_inside)
  have kept : ∀ q, v ≠ P.petal q := fun q same => outside (same ▸ P.petal_inside q)
  rcases P.attachments p v edge away kept with hat | free | start | finish
  · exact (outside (P.hat_inside hat)).elim
  · exact Or.inr (Or.inr ⟨p.1,free⟩)
  · exact Or.inl start.2.2
  · exact Or.inr (Or.inl finish.2.2)

theorem exterior_triangle (v u w : V) (outside : v ∉ P.cluster)
    (first : u ∈ P.cluster) (second : w ∈ P.cluster)
    (uv : G.Adj u v) (wv : G.Adj w v) (edge : G.Adj u w) :
    v = P.start ∨ v = P.finish ∨ ∃ i, v = P.free i := by
  by_cases active : ∃ p, u = P.petal p
  · obtain ⟨p,rfl⟩ := active
    exact petal_outside P p v uv outside
  by_cases other : ∃ p, w = P.petal p
  · obtain ⟨p,rfl⟩ := other
    exact petal_outside P p v wv outside
  have firstKept : ∀ p, u ≠ P.petal p := by simpa only [not_exists] using active
  have secondKept : ∀ p, w ≠ P.petal p := by simpa only [not_exists] using other
  exact (P.rigid_independent first second firstKept secondKept edge).elim

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (rotation : SimpleGraphDartRotation.Data G) (tri : Triangular rotation)

abbrev Dart := SingleClusterFacialNormalization.Dart (G := G) P.cluster
abbrev carrier := SingleClusterFacialNormalization.carrier rotation tri P.cluster

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
include tri in
theorem outside_digon (x : Dart P) (outside : x.val.fst ∉ P.cluster)
    (two : (carrier P rotation tri).face ((carrier P rotation tri).face x) = x) :
    x.val.fst = P.start ∨ x.val.fst = P.finish ∨ ∃ i, x.val.fst = P.free i := by
  let φ := (QuotientDartGeometry.original rotation).face
  obtain ⟨first,second⟩ := SingleClusterFacialNormalization.digon_middle
    rotation tri P.cluster x outside two
  have uv : G.Adj (φ x.val).fst x.val.fst := by
    rw [QuotientDigonDeletion.original_face_source]
    exact x.val.adj.symm
  have wv : G.Adj (φ x.val).snd x.val.fst := by
    have edge := (φ (φ x.val)).adj
    dsimp only [φ] at edge ⊢
    simpa only [QuotientDigonDeletion.original_face_source,
      SingleClusterFacialNormalization.second_target rotation tri] using edge
  exact exterior_triangle P x.val.fst (φ x.val).fst (φ x.val).snd
    outside first second uv wv (φ x.val).adj

include tri in
theorem no_digons (v : V) (outside : v ∉ P.cluster)
    (notStart : v ≠ P.start) (notFinish : v ≠ P.finish)
    (notFree : ∀ i, v ≠ P.free i) :
    SingleClusterFacialNormalization.digons rotation tri P.cluster v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x member
  have property : (carrier P rotation tri).face ((carrier P rotation tri).face x) = x ∧
      SingleClusterFacialNormalization.label P.cluster x =
        SingleClusterFacialNormalization.Q P.cluster v := by
    simpa only [SingleClusterFacialNormalization.digons,Finset.mem_filter,
      Finset.mem_univ,true_and] using member
  obtain ⟨two,observed⟩ := property
  have live : SingleClusterQuotient.quotient P.cluster v ≠ none :=
    fun same => outside ((SingleClusterQuotient.quotient_none P.cluster v).mp same)
  have source := SingleClusterQuotient.single P.cluster live observed.symm
  have away : x.val.fst ∉ P.cluster := fun inside => outside (source.symm ▸ inside)
  rcases outside_digon P rotation tri x away two with start | finish | ⟨i,free⟩
  · exact notStart (source.trans start)
  · exact notFinish (source.trans finish)
  · exact notFree i (source.trans free)

include tri in
theorem no_digons_of_remote (v : V) (outside : v ∉ P.cluster)
    (remote : ∀ w ∈ P.cluster, ¬ G.Adj w v) :
    SingleClusterFacialNormalization.digons rotation tri P.cluster v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x member
  have property : (carrier P rotation tri).face ((carrier P rotation tri).face x) = x ∧
      SingleClusterFacialNormalization.label P.cluster x =
        SingleClusterFacialNormalization.Q P.cluster v := by
    simpa only [SingleClusterFacialNormalization.digons,Finset.mem_filter,
      Finset.mem_univ,true_and] using member
  obtain ⟨two,observed⟩ := property
  have live : SingleClusterQuotient.quotient P.cluster v ≠ none :=
    fun same => outside ((SingleClusterQuotient.quotient_none P.cluster v).mp same)
  have source := SingleClusterQuotient.single P.cluster live observed.symm
  have away : x.val.fst ∉ P.cluster := fun inside => outside (source.symm ▸ inside)
  have middle := SingleClusterFacialNormalization.digon_middle rotation tri P.cluster x away two
  have edge : G.Adj ((QuotientDartGeometry.original rotation).face x.val).fst x.val.fst := by
    rw [QuotientDigonDeletion.original_face_source]
    exact x.val.adj.symm
  exact remote _ middle.1 (source ▸ edge)

end
end FourColor.AdjacentTipFanDigons
