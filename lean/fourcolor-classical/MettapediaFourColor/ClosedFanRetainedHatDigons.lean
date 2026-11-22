import MettapediaFourColor.ClosedFanRetainedHatTriangles
import MettapediaFourColor.SingleClusterFacialNormalization

/-!
# Only the retained tip and free ports can lose fan incidences

An exterior digon has an internal cluster edge in its original triangle.
The uniform whole-graph triangle classification identifies its exterior
source as the retained tip or a free port. Every other exterior vertex
therefore keeps its native degree through triangular normalization.
-/
namespace FourColor.ClosedFanRetainedHatDigons

open SimpleGraph PairedFanReconstruction ClosedPairedFanConstant
open ClosedFanRetainedHatQuotient
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {k : ℕ} {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
  [DecidableRel H.Adj] (port : Fin (Size (k + 1)) → W)
  (injective : Function.Injective port)
  (independent : ∀ i j : Fin (k + 1),
    ¬ H.Adj (port (hat i.castSucc)) (port (hat j.castSucc)))
  (rotation : Data (graph (H := H) port)) (tri : Triangular rotation)

abbrev K := cluster port
abbrev Dart := SingleClusterFacialNormalization.Dart (G := graph (H := H) port) (K port)
abbrev carrier := SingleClusterFacialNormalization.carrier rotation tri (K port)

omit [Fintype W] [DecidableEq W] [DecidableRel H.Adj] in
include injective independent tri in
theorem outside_digon (x : Dart (H := H) port) (away : x.val.fst ∉ K port)
    (two : (carrier port rotation tri).face ((carrier port rotation tri).face x) = x) :
    x.val.fst = .inl (port tip) ∨
      ∃ i : Fin (k + 1), x.val.fst = .inl (port (free i)) := by
  let φ := (QuotientDartGeometry.original rotation).face
  obtain ⟨first,second⟩ := SingleClusterFacialNormalization.digon_middle
    rotation tri (K port) x away two
  have uv : (graph (H := H) port).Adj (φ x.val).fst x.val.fst := by
    rw [QuotientDigonDeletion.original_face_source]
    exact x.val.adj.symm
  have tv : (graph (H := H) port).Adj (φ x.val).snd x.val.fst := by
    have edge := (φ (φ x.val)).adj
    dsimp only [φ] at edge ⊢
    simpa only [QuotientDigonDeletion.original_face_source,
      SingleClusterFacialNormalization.second_target rotation tri] using edge
  exact ClosedFanRetainedHatTriangles.exterior_triangle port injective independent
    x.val.fst (φ x.val).fst (φ x.val).snd away first second uv tv (φ x.val).adj

include injective independent tri in
theorem no_digons (v : Vertex W (k + 1)) (away : v ∉ K port)
    (notTip : v ≠ .inl (port tip))
    (notFree : ∀ i : Fin (k + 1), v ≠ .inl (port (free i))) :
    SingleClusterFacialNormalization.digons rotation tri (K port) v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x member
  have property : (carrier port rotation tri).face ((carrier port rotation tri).face x) = x ∧
      SingleClusterFacialNormalization.label (K port) x =
        SingleClusterFacialNormalization.Q (K port) v := by
    simpa only [SingleClusterFacialNormalization.digons,Finset.mem_filter,
      Finset.mem_univ,true_and] using member
  obtain ⟨two,observed⟩ := property
  have live : SingleClusterQuotient.quotient (K port) v ≠ none :=
    fun same => away ((SingleClusterQuotient.quotient_none (K port) v).mp same)
  have source := SingleClusterQuotient.single (K port) live observed.symm
  have outside : x.val.fst ∉ K port := fun inside => away (source.symm ▸ inside)
  rcases outside_digon port injective independent rotation tri x outside two with tip | ⟨i,free⟩
  · exact notTip (source.trans tip)
  · exact notFree i (source.trans free)

end
end FourColor.ClosedFanRetainedHatDigons
