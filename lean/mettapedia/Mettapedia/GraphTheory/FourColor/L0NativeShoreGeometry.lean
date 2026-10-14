import Mettapedia.GraphTheory.FourColor.L0ShoreBoundary
import Mettapedia.GraphTheory.FourColor.OpenTangleInteriorFaces

/-! # Native L₀ admission supplies connected exterior geometry

Deleting at most two source vertices must preserve connectedness.
The source's faces have length at least five, and the expanded map's
faces have length at most six. These independently available geometric
conditions rule out the only possible disconnected exterior return:
it puts both lengthening arcs in one face, raising its perimeter by two.

The conclusion supplies connectedness and cyclic first return. It
does not supply a successful colouring history.
-/

namespace Mettapedia.GraphTheory.FourColor.L0NativeShoreGeometry

open Equiv Equiv.Perm
open FullereneL0ColourContract FullereneL0Geometry L0ShoreBoundary
open GoertzelV24OpenTangleComposition GoertzelV24CompositeSeamMultigraph
open GoertzelV24BoundaryEssentialGluing.Multigraph
open GoertzelV24TwoEdgeCutMinimality OpenTangleMarkedFace OpenTanglePortReplacement
open OpenTangleInteriorFaces

noncomputable section
attribute [local instance] Classical.propDecidable

def rightFaceSize {W J : Type*} [Fintype W] [DecidableEq W]
    [Fintype J] [DecidableEq J] (piece : OpenTangleData W J (Fin 6))
    (tau : Perm (Fin 6)) (p : Fin 6) : Nat :=
  (Finset.univ.filter fun d => (chart piece tau).SameCycle (.inl p) (.inr d)).card

theorem disconnected_tree_face : rightFaceSize tree disconnectedReturn 2 = 2 := by
  decide +kernel

theorem disconnected_pentagons_face : rightFaceSize pentagons disconnectedReturn 2 = 4 := by
  decide +kernel

variable {V I L : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  (outside : OpenTangleData V I L) (seam : L ≃ Fin 6)

private theorem right_face_card {W J : Type*} [Fintype W] [DecidableEq W]
    [Fintype J] [DecidableEq J] (piece : OpenTangleData W J (Fin 6)) (p : Fin 6) :
    (Finset.univ.filter fun d : J ⊕ Fin 6 =>
      (outside.composeRotationSystem piece seam).phi.SameCycle
        (composeDartEquiv (.inl (.inr (seam.symm p)))) (composeDartEquiv (.inr d))).card =
      rightFaceSize piece (shoreReturn outside seam) p := by
  congr 1
  ext d
  simp only [rightFaceSize, Finset.mem_filter, Finset.mem_univ, true_and]
  exact right_sameCycle outside piece seam p d

set_option backward.isDefEq.respectTransparency false in
/-- The unchanged exterior darts stay in the same face; the replaced
piece contributes two more darts to that face. -/
theorem disconnected_face_increases
    (code : shoreReturn outside seam = disconnectedReturn) :
    ((outside.composeRotationSystem pentagons seam).faceOrbit
      (composeDartEquiv (.inl (.inr (seam.symm 2))))).card =
      ((outside.composeRotationSystem tree seam).faceOrbit
        (composeDartEquiv (.inl (.inr (seam.symm 2))))).card + 2 := by
  have old := face_card_split outside tree seam (.inr (seam.symm 2))
  have new := face_card_split outside pentagons seam (.inr (seam.symm 2))
  have oldRight := right_face_card outside seam tree 2
  have newRight := right_face_card outside seam pentagons 2
  rw [code, disconnected_tree_face] at oldRight
  rw [code, disconnected_pentagons_face] at newRight
  have oldRight' :
      (Finset.univ.filter fun d : OldD =>
        (outside.composeRotationSystem tree seam).phi.SameCycle
          (composeDartEquiv (.inl (.inr (seam.symm 2)))) (composeDartEquiv (.inr d))).card = 2 := by
    convert oldRight using 1
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have newRight' :
      (Finset.univ.filter fun d : NewD =>
        (outside.composeRotationSystem pentagons seam).phi.SameCycle
          (composeDartEquiv (.inl (.inr (seam.symm 2)))) (composeDartEquiv (.inr d))).card = 4 := by
    convert newRight using 1
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have retained :
      (Finset.univ.filter fun d : I ⊕ L =>
        (outside.composeRotationSystem tree seam).phi.SameCycle
          (composeDartEquiv (.inl (.inr (seam.symm 2)))) (composeDartEquiv (.inl d))).card =
      (Finset.univ.filter fun d : I ⊕ L =>
        (outside.composeRotationSystem pentagons seam).phi.SameCycle
          (composeDartEquiv (.inl (.inr (seam.symm 2)))) (composeDartEquiv (.inl d))).card := by
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact exterior_sameCycle_iff tree pentagons same_return outside seam _ d
  have old' := old.trans (congrArg (fun n =>
    (Finset.univ.filter fun d : I ⊕ L =>
      (outside.composeRotationSystem tree seam).phi.SameCycle
        (composeDartEquiv (.inl (.inr (seam.symm 2)))) (composeDartEquiv (.inl d))).card + n)
    oldRight')
  have new' := new.trans (congrArg (fun n =>
    (Finset.univ.filter fun d : I ⊕ L =>
      (outside.composeRotationSystem pentagons seam).phi.SameCycle
        (composeDartEquiv (.inl (.inr (seam.symm 2)))) (composeDartEquiv (.inl d))).card + n)
    newRight')
  omega

/-- Native endpoint hypotheses supply both geometric guards. No
colouring or repair assumption occurs in their derivation. -/
theorem connected_and_cyclic
    (hthree : ThreeConnectedSource outside seam)
    (hmap : BridgelessSphericalCubicMapData (outside.composeRotationSystem tree seam))
    (oldFaces : ∀ d, 5 ≤ ((outside.composeRotationSystem tree seam).faceOrbit d).card)
    (newFaces : ∀ d, ((outside.composeRotationSystem pentagons seam).faceOrbit d).card ≤ 6) :
    (sideMultigraph outside).Connected ∧ shoreReturn outside seam = cycle⁻¹ := by
  rcases component_cycle_counts outside seam hthree hmap with ⟨one, _⟩ | ⟨two, _⟩
  · exact ⟨shore_connected_of_one outside one, connected_return outside seam one hthree hmap⟩
  · have code := disconnected_return outside seam two hthree hmap
    have increase := disconnected_face_increases outside seam code
    have old := oldFaces (composeDartEquiv (.inl (.inr (seam.symm 2))))
    have new := newFaces (composeDartEquiv (.inl (.inr (seam.symm 2))))
    omega

/-- The exact first-return law in the supplied six ordered port names. -/
theorem ordered_return
    (hthree : ThreeConnectedSource outside seam)
    (hmap : BridgelessSphericalCubicMapData (outside.composeRotationSystem tree seam))
    (oldFaces : ∀ d, 5 ≤ ((outside.composeRotationSystem tree seam).faceOrbit d).card)
    (newFaces : ∀ d, ((outside.composeRotationSystem pentagons seam).faceOrbit d).card ≤ 6)
    (p : Fin 6) :
    returnCode outside (seam.symm p) = seam.symm (p - 1) := by
  have code := (connected_and_cyclic outside seam hthree hmap oldFaces newFaces).2
  have point := Equiv.congr_fun code p
  apply seam.injective
  simpa [shoreReturn, Equiv.permCongr_apply, cycle] using point

/-- The existing strict geometric reduction consumes the newly derived
connected-shore guard. Colouring selection remains a separate theorem. -/
theorem reduction_geometry {V0 I0 L0 : Type}
    [Fintype V0] [DecidableEq V0] [Fintype I0] [DecidableEq I0]
    [Fintype L0] [DecidableEq L0]
    (exterior : OpenTangleData V0 I0 L0) (matching : L0 ≃ Fin 6)
    (hthree : ThreeConnectedSource exterior matching)
    (hsmall : BridgelessSphericalCubicMapData (exterior.composeRotationSystem tree matching))
    (hlarge : BridgelessSphericalCubicMapData (exterior.composeRotationSystem pentagons matching))
    (oldFaces : ∀ d, 5 ≤ ((exterior.composeRotationSystem tree matching).faceOrbit d).card)
    (newFaces : ∀ d, ((exterior.composeRotationSystem pentagons matching).faceOrbit d).card ≤ 6) :
    (sideMultigraph exterior).Connected ∧
      shoreReturn exterior matching = cycle⁻¹ ∧
      BridgelessSphericalCubicMapData (exterior.composeRotationSystem tree matching) ∧
      Fintype.card (V0 ⊕ Fin 4) < Fintype.card (V0 ⊕ Fin 8) := by
  obtain ⟨connected, code⟩ :=
    connected_and_cyclic exterior matching hthree hsmall oldFaces newFaces
  exact ⟨connected, code, smaller_geometry exterior matching connected hlarge⟩

end
end Mettapedia.GraphTheory.FourColor.L0NativeShoreGeometry
