import MettapediaFourColor.NativeBandSourceCaps
import MettapediaFourColor.CappedBandCapEdges

/-!
# Every original edge is reconstructed in the native capped-band source

Retained edges lie in one actual induced cap. Every edge meeting a deleted
vertex belongs to its proved complete band star. The original source can
therefore be mapped into the constructed source without any omitted edge.
-/
namespace FourColor.NativeBandSource
open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalOverlap CylinderDarts BandStarGeometry
open NativeBandCells.Cells GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] {G : SimpleGraph V} {rotation : Data G}
  {c : Equiv.Perm I} {k : ℕ} (s : NativeBandCells.Cells G rotation c k)
  (noFixed : ∀ i, c i ≠ i) (positive : 0 < k) (tri : Triangular rotation)
  (cyclic : rotation.IsVertexwiseCyclic) (noDouble : ∀ i, c (c i) ≠ i)
  (root : I) (columns : ∀ i j, c.SameCycle i j)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 4 ≤ G.degree v)

local notation "cut" => s.occurrence noFixed positive tri cyclic noDouble root columns
local notation "R" => capSystem s noFixed positive tri cyclic noDouble root columns
local notation "C" => caps s noFixed positive tri cyclic noDouble root columns sphere low
local notation "equivalence" => vertexEquiv s noFixed positive tri cyclic noDouble root columns sphere
local notation "sourceGraph" => CappedBand.primal c R C root noFixed k

theorem encode_row (r : Row k) (i : I) :
    (equivalence).symm (s.hom (r,i)) = CappedBand.rowVertex c R C k r i := by
  apply (equivalence).symm_apply_eq.mpr
  exact (row_evaluate s noFixed positive tri cyclic noDouble root columns sphere low r i).symm

theorem edge_from_deleted (v w : V) (deleted : v ∉ s.keep) (edge : G.Adj v w) :
    (sourceGraph).Adj ((equivalence).symm v) ((equivalence).symm w) := by
  have member : v ∈ s.removed := by
    simpa only [keep,Finset.mem_compl,not_not] using deleted
  obtain ⟨r,i,rfl⟩ := (s.removed_iff v).mp member
  obtain ⟨j,equal⟩ := s.star tri r i cyclic noFixed w edge
  rw [← equal,encode_row,encode_row]
  exact (CappedBand.bandHom c R C root noFixed k).map_adj (adjacent c k noFixed r i j)

theorem original_edge (v w : V) (edge : G.Adj v w) :
    (sourceGraph).Adj ((equivalence).symm v) ((equivalence).symm w) := by
  by_cases first : v ∈ s.keep
  · by_cases last : w ∈ s.keep
    · obtain ⟨side,left,right⟩ := (cut).retained_edges sphere v w first last edge
      let a : Region s noFixed positive tri cyclic noDouble root columns side := ⟨v,left⟩
      let b : Region s noFixed positive tri cyclic noDouble root columns side := ⟨w,right⟩
      have smaller : (rotationPrimalGraph (R side)).Adj a b := by
        change (rotationPrimalGraph ((cut).data side).toRotationSystem).Adj a b
        rw [EulerianSimpleColouring.primal]
        exact edge
      have one : (equivalence).symm v = .inl ⟨side,a⟩ :=
        (equivalence).symm_apply_eq.mpr rfl
      have two : (equivalence).symm w = .inl ⟨side,b⟩ :=
        (equivalence).symm_apply_eq.mpr rfl
      rw [one,two]
      exact (CappedBand.capHom c R C root noFixed k side).map_adj smaller
    · exact (edge_from_deleted s noFixed positive tri cyclic noDouble root columns
        sphere low w v last edge.symm).symm
  · exact edge_from_deleted s noFixed positive tri cyclic noDouble root columns
      sphere low v w first edge

def originalHom : G →g sourceGraph where
  toFun := (equivalence).symm
  map_rel' := by
    intro v w edge
    exact original_edge s noFixed positive tri cyclic noDouble root columns sphere low v w edge

end
end FourColor.NativeBandSource
