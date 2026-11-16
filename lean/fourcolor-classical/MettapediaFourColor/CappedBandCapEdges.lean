import MettapediaFourColor.CappedBandEdges

/-! # Every original cap edge survives in the capped band -/
namespace FourColor.CappedBand
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk TriangularDiskDouble GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {I : Type*} {V E : Bool → Type*}
  [Fintype I] [DecidableEq I]
  [∀ side, Fintype (V side)] [∀ side, DecidableEq (V side)]
  [∀ side, Fintype (E side)] [∀ side, DecidableEq (E side)]
  (c : Perm I) (R : ∀ side, RotationSystem (V side) (E side))
  (caps : ∀ side, Cap (R side) (capStep c side)) (root : I)
  (noFixed : ∀ i, c i ≠ i) (k : ℕ)

theorem cap_face_edge (side : Bool) (d : Inner (R side)) :
    (primal c R caps root noFixed k).Adj (.inl ⟨side,(R side).vertOf d.val⟩)
      (.inl ⟨side,(R side).vertOf ((R side).alpha d.val)⟩) := by
  have edge := face_adj c R caps root noFixed k (.inl ⟨side,d⟩)
  change (primal c R caps root noFixed k).Adj (.inl ⟨side,(R side).vertOf d.val⟩)
    (.inl ⟨side,(R side).vertOf (innerPhi (R side) d).val⟩) at edge
  simpa only [phi_val,source_phi] using edge

theorem cap_adjacent (side : Bool) (v w : V side)
    (edge : (rotationPrimalGraph (R side)).Adj v w) :
    (primal c R caps root noFixed k).Adj (.inl ⟨side,v⟩) (.inl ⟨side,w⟩) := by
  obtain ⟨d,rfl,rfl⟩ := edge
  rcases edges_have_inner_face (R side) (caps side).geometry.cyclic
    (caps side).geometry.outer_simple (caps side).geometry.minimum d with first | last
  · exact cap_face_edge c R caps root noFixed k side ⟨d,first⟩
  · simpa only [(R side).alpha_involutive] using
      (cap_face_edge c R caps root noFixed k side ⟨(R side).alpha d,last⟩).symm

def capHom (side : Bool) : rotationPrimalGraph (R side) →g primal c R caps root noFixed k where
  toFun v := .inl ⟨side,v⟩
  map_rel' := by
    intro v w edge
    exact cap_adjacent c R caps root noFixed k side v w edge

end
end FourColor.CappedBand
