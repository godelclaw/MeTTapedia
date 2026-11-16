import MettapediaFourColor.NativeBandSourceVertices

/-!
# Native cap seams registered in the original band columns

The cap-extraction theorem uses a common face direction. Reindexing the
right cap restores the original column names and its opposite boundary
direction. Every cap port evaluates to its precise original end vertex.
-/
namespace FourColor.NativeBandSource
open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalOverlap CylinderDarts BandStarGeometry
open NativeBandCells.Cells IndexedTriangularDisk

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

local notation "cut" => s.occurrence noFixed positive tri cyclic noDouble root columns

abbrev capSystem (side : Bool) := ((cut).data side).toRotationSystem

theorem inverse_index_step (i : I) : (CyclicBoundaryIndex.reverse c).symm (c.symm i) =
    c ((CyclicBoundaryIndex.reverse c).symm i) := by
  let f := CyclicBoundaryIndex.reverse c
  have forward (j : I) : f (c j) = c.symm (f j) := by
    apply c.eq_symm_apply.mpr
    simpa only [c.symm_apply_apply] using (CyclicBoundaryIndex.reverse_step c (c j)).symm
  apply f.injective
  rw [f.apply_symm_apply,forward,f.apply_symm_apply]

variable (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 4 ≤ G.degree v)

def caps (side : Bool) :
    Cap (capSystem s noFixed positive tri cyclic noDouble root columns side)
      (CappedBand.capStep c side) := by
  cases side
  · exact (cut).cap sphere low false
  · exact ((cut).cap sphere low true).reindex c.symm (CyclicBoundaryIndex.reverse c).symm
      (inverse_index_step (c := c))

theorem port_evaluate (side : Bool) (i : I) :
    ((caps s noFixed positive tri cyclic noDouble root columns sphere low side).port i).val =
      s.endPoint side i := by
  cases side
  · rfl
  · change s.endPoint true (CyclicBoundaryIndex.reverse c
      ((CyclicBoundaryIndex.reverse c).symm i)) = s.endPoint true i
    rw [(CyclicBoundaryIndex.reverse c).apply_symm_apply]

theorem row_evaluate (r : Row k) (i : I) :
    evaluate s noFixed positive tri cyclic noDouble root columns
      (CappedBand.rowVertex c (capSystem s noFixed positive tri cyclic noDouble root columns)
        (caps s noFixed positive tri cyclic noDouble root columns sphere low) k r i) = s.hom (r,i) := by
  by_cases zero : r.val = 0
  · have same : r = 0 := Fin.ext zero
    subst r
    rw [CappedBand.row_first]
    exact port_evaluate s noFixed positive tri cyclic noDouble root columns sphere low false i
  · by_cases last : r.val = k+1
    · have same : r = Fin.last (k+1) := Fin.ext last
      subst r
      rw [CappedBand.row_last]
      exact port_evaluate s noFixed positive tri cyclic noDouble root columns sphere low true i
    · rw [CappedBand.rowVertex,dite_eq_right zero,dite_eq_right last]
      change s.hom (middle k ⟨r.val-1,_⟩,i) = s.hom (r,i)
      apply congrArg s.hom
      apply Prod.ext
      · apply Fin.ext
        change r.val-1+1 = r.val
        omega
      · rfl

end
end FourColor.NativeBandSource
