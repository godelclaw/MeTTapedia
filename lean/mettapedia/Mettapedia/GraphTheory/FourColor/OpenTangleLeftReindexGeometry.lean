import Mettapedia.GraphTheory.FourColor.GoertzelV24OpenTangleBoundaryReindexColor
import Mettapedia.GraphTheory.FourColor.OpenTangleBoundaryReindexWitness

/-! # Exact geometry under left seam coordinate changes

The existing dart equivalence for a reindexed left boundary also commutes
with rotation. It therefore preserves the full spherical cubic induction
class. No new graph operation or colouring choice is introduced.
-/

namespace Mettapedia.GraphTheory.FourColor.GoertzelV24OpenTangleBoundaryReindexColor

open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24TwoEdgeCutMinimality

noncomputable section
universe u
variable {V W I J L S R : Type u}
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  [Fintype R] [DecidableEq R]
  (left : OpenTangleData V I L) (right : OpenTangleData W J R)
  (matching : L ≃ R) (coordinate : L ≃ S)

theorem reindexedLeftCompositeDartEquiv_reassoc (x : (I ⊕ S) ⊕ (J ⊕ R)) :
    reindexedLeftCompositeDartEquiv left right matching coordinate (composeDartEquiv x) =
      composeDartEquiv (Equiv.sumCongr
        (boundaryReindexDartEquiv coordinate.symm) (Equiv.refl _) x) := by
  rcases x with (i | s) | (j | r) <;> rfl

theorem reindexedLeftCompositeDartEquiv_rotation
    (d : (reindexedLeftCompositeRS left right matching coordinate).D) :
    reindexedLeftCompositeDartEquiv left right matching coordinate
        ((reindexedLeftCompositeRS left right matching coordinate).rho d) =
      (left.composeRotationSystem right matching).rho
        (reindexedLeftCompositeDartEquiv left right matching coordinate d) := by
  obtain ⟨x, rfl⟩ := composeDartEquiv.surjective d
  change reindexedLeftCompositeDartEquiv left right matching coordinate
    (composeDartEquiv ((Equiv.sumCongr (left.reindexBoundary coordinate.symm).rho right.rho)
      (composeDartEquiv.symm (composeDartEquiv x)))) =
    composeDartEquiv ((Equiv.sumCongr left.rho right.rho)
      (composeDartEquiv.symm
        (reindexedLeftCompositeDartEquiv left right matching coordinate (composeDartEquiv x))))
  rw [Equiv.symm_apply_apply, reindexedLeftCompositeDartEquiv_reassoc,
    reindexedLeftCompositeDartEquiv_reassoc, Equiv.symm_apply_apply]
  cases x with
  | inl x =>
    exact congrArg (composeDartEquiv ∘ Sum.inl)
      ((OpenTangleIsomorphism.boundaryReindex left coordinate.symm).rotation x)
  | inr x => rfl

/-- A coordinate change preserves the full class, including original rotations. -/
theorem reindexedLeftComposite_class
    (h : BridgelessSphericalCubicMapData (left.composeRotationSystem right matching)) :
    BridgelessSphericalCubicMapData (reindexedLeftCompositeRS left right matching coordinate) := by
  let d := reindexedLeftCompositeDartEquiv left right matching coordinate
  apply RotationSystemExactTransport.mapClass _ _ d.symm (Equiv.refl _) _ _ _ h
  · intro x
    apply d.injective
    rw [Equiv.apply_symm_apply, reindexedLeftCompositeDartEquiv_alpha,
      Equiv.apply_symm_apply]
  · intro x
    have hx := reindexedLeftCompositeDartEquiv_vertOf left right matching coordinate
      (d.symm x)
    change (reindexedLeftCompositeRS left right matching coordinate).vertOf (d.symm x) =
      (left.composeRotationSystem right matching).vertOf (d (d.symm x)) at hx
    rw [d.apply_symm_apply] at hx
    exact hx.symm
  · intro x
    apply d.injective
    rw [Equiv.apply_symm_apply, reindexedLeftCompositeDartEquiv_rotation,
      Equiv.apply_symm_apply]

end
end Mettapedia.GraphTheory.FourColor.GoertzelV24OpenTangleBoundaryReindexColor
