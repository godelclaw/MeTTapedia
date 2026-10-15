import Mettapedia.GraphTheory.FourColor.L0NativeShoreGeometry

/-! # The two end faces forced by native L₀ admission

In the connected native boundary order, each of the six sectors is a
different actual face. The two sectors at the path ends gain exactly one
dart when the path is replaced by the rim. Source perimeter at least five
and target perimeter at most six therefore force two distinct source
pentagons, each becoming a target hexagon. No colouring is assumed.
-/

namespace Mettapedia.GraphTheory.FourColor.L0NativeEndFaces

open Equiv Equiv.Perm
open FullereneL0ColourContract FullereneL0Geometry L0ShoreBoundary
open L0NativeShoreGeometry OpenTangleInteriorFaces
open GoertzelV24OpenTangleComposition GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24TwoEdgeCutMinimality OpenTangleMarkedFace OpenTanglePortReplacement

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def increment (p : Fin 6) : Nat := if p = 2 ∨ p = 5 then 1 else 0

private theorem local_perimeter_change : ∀ p : Fin 6,
    rightFaceSize pentagons cycle⁻¹ p = rightFaceSize tree cycle⁻¹ p + increment p := by
  decide +kernel

private theorem local_sector_separation : ∀ p q : Fin 6,
    (chart tree cycle⁻¹).SameCycle (.inl p) (.inr (tree.rho (.inr q))) ↔ p = q := by
  decide +kernel

variable {V I L : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  (outside : OpenTangleData V I L) (seam : L ≃ Fin 6)

/-- The same exterior face contributes the same number of retained darts.
Only sectors two and five gain a dart from the replacement. -/
theorem perimeter_change (code : shoreReturn outside seam = cycle⁻¹) (p : Fin 6) :
    ((outside.composeRotationSystem pentagons seam).faceOrbit
      (composeDartEquiv (.inl (.inr (seam.symm p))))).card =
      ((outside.composeRotationSystem tree seam).faceOrbit
        (composeDartEquiv (.inl (.inr (seam.symm p))))).card + increment p := by
  have old := face_card_split outside tree seam (.inr (seam.symm p))
  have new := face_card_split outside pentagons seam (.inr (seam.symm p))
  have oldRight := right_face_card outside seam tree p
  have newRight := right_face_card outside seam pentagons p
  rw [code] at oldRight newRight
  have oldRight' :
      (Finset.univ.filter fun d : OldD =>
        (outside.composeRotationSystem tree seam).phi.SameCycle
          (composeDartEquiv (.inl (.inr (seam.symm p)))) (composeDartEquiv (.inr d))).card =
        rightFaceSize tree cycle⁻¹ p := by
    convert oldRight using 1
    congr 1
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have newRight' :
      (Finset.univ.filter fun d : NewD =>
        (outside.composeRotationSystem pentagons seam).phi.SameCycle
          (composeDartEquiv (.inl (.inr (seam.symm p)))) (composeDartEquiv (.inr d))).card =
        rightFaceSize pentagons cycle⁻¹ p := by
    convert newRight using 1
    congr 1
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have retained :
      (Finset.univ.filter fun d : I ⊕ L =>
        (outside.composeRotationSystem tree seam).phi.SameCycle
          (composeDartEquiv (.inl (.inr (seam.symm p)))) (composeDartEquiv (.inl d))).card =
      (Finset.univ.filter fun d : I ⊕ L =>
        (outside.composeRotationSystem pentagons seam).phi.SameCycle
          (composeDartEquiv (.inl (.inr (seam.symm p)))) (composeDartEquiv (.inl d))).card := by
    congr 1
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact exterior_sameCycle_iff tree pentagons same_return outside seam _ d
  have delta := local_perimeter_change p
  rw [oldRight'] at old
  rw [newRight'] at new
  rw [retained] at old
  omega

/-- Each ordered sector belongs to a distinct actual source face. This
is cofaciality in the sewn rotation, not a distinction between port names. -/
theorem sector_sameCycle_iff (code : shoreReturn outside seam = cycle⁻¹) (p q : Fin 6) :
    (outside.composeRotationSystem tree seam).phi.SameCycle
      (composeDartEquiv (.inl (.inr (seam.symm p))))
      (composeDartEquiv (.inl (.inr (seam.symm q)))) ↔ p = q := by
  constructor
  · intro together
    have step := together.apply_right
    have moved : (outside.composeRotationSystem tree seam).phi
        (composeDartEquiv (.inl (.inr (seam.symm q)))) =
        composeDartEquiv (.inr (tree.rho (.inr q))) := by
      rw [compose_phi]
      change composeDartEquiv (.inr (tree.rho (.inr (seam (seam.symm q))))) = _
      rw [seam.apply_symm_apply]
    rw [moved] at step
    have observed := (right_sameCycle outside tree seam p (tree.rho (.inr q))).mp step
    change (chart tree (shoreReturn outside seam)).SameCycle _ _ at observed
    rw [code] at observed
    exact (local_sector_separation p q).mp observed
  · rintro rfl
    exact SameCycle.rfl

/-- Endpoint face bounds force the end sectors to be source pentagons and
target hexagons. Exterior arc lengths remain unrestricted. -/
theorem end_face_sizes (code : shoreReturn outside seam = cycle⁻¹)
    (oldFaces : ∀ d, 5 ≤ ((outside.composeRotationSystem tree seam).faceOrbit d).card)
    (newFaces : ∀ d, ((outside.composeRotationSystem pentagons seam).faceOrbit d).card ≤ 6)
    (p : Fin 6) (ending : p = 2 ∨ p = 5) :
    ((outside.composeRotationSystem tree seam).faceOrbit
      (composeDartEquiv (.inl (.inr (seam.symm p))))).card = 5 ∧
    ((outside.composeRotationSystem pentagons seam).faceOrbit
      (composeDartEquiv (.inl (.inr (seam.symm p))))).card = 6 := by
  have change := perimeter_change outside seam code p
  have inc : increment p = 1 := by simp [increment,ending]
  rw [inc] at change
  have old := oldFaces (composeDartEquiv (.inl (.inr (seam.symm p))))
  have new := newFaces (composeDartEquiv (.inl (.inr (seam.symm p))))
  omega

/-- Independently admitted native endpoints supply both marked pentagons
and their distinction, using the already established native shore order. -/
theorem native_end_faces
    (three : ThreeConnectedSource outside seam)
    (small : BridgelessSphericalCubicMapData (outside.composeRotationSystem tree seam))
    (oldFaces : ∀ d, 5 ≤ ((outside.composeRotationSystem tree seam).faceOrbit d).card)
    (newFaces : ∀ d, ((outside.composeRotationSystem pentagons seam).faceOrbit d).card ≤ 6) :
    (∀ p : Fin 6, p = 2 ∨ p = 5 →
      ((outside.composeRotationSystem tree seam).faceOrbit
        (composeDartEquiv (.inl (.inr (seam.symm p))))).card = 5 ∧
      ((outside.composeRotationSystem pentagons seam).faceOrbit
        (composeDartEquiv (.inl (.inr (seam.symm p))))).card = 6) ∧
    ¬ (outside.composeRotationSystem tree seam).phi.SameCycle
      (composeDartEquiv (.inl (.inr (seam.symm 2))))
      (composeDartEquiv (.inl (.inr (seam.symm 5)))) := by
  have code := (connected_and_cyclic outside seam three small oldFaces newFaces).2
  refine ⟨end_face_sizes outside seam code oldFaces newFaces,?_⟩
  rw [sector_sameCycle_iff outside seam code]
  decide +kernel

end
end Mettapedia.GraphTheory.FourColor.L0NativeEndFaces
