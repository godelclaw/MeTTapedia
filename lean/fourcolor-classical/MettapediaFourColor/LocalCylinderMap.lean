import MettapediaFourColor.LocalTriangleCentres
import Mettapedia.GraphTheory.FourColor.GoertzelV24StellarRotationSystem

/-!
# An embedded dual with the original triangular cylinder's darts

The vertex permutation is conjugate to the old face permutation,
and the new faces follow the old vertex rotations. This identifies
the faces individually and separates both sides of every edge.
-/
namespace FourColor.Augment.Local.Barrel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrderedCutFaceReturnProfile
open CylinderDarts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

theorem reversal (d : D k) :
    (directedEquiv k d).symm = directedEquiv k (CylinderDarts.flip k turn d) := by
  apply SimpleGraph.Dart.ext
  change (center (CylinderDarts.flip k turn d),center d) =
    (center (CylinderDarts.flip k turn d),center (CylinderDarts.flip k turn
      (CylinderDarts.flip k turn d)))
  rw [CylinderDarts.flip_flip]

def data (k : ℕ) : Data (graph k) where
  vertexRotation := (directedEquiv k).permCongr (phi k)
  vertexRotation_fst := by
    intro x
    obtain ⟨d,rfl⟩ := (directedEquiv k).surjective x
    change (directedEquiv k (phi k ((directedEquiv k).symm (directedEquiv k d)))).fst = _
    rw [Equiv.symm_apply_apply]
    rfl
  outer := directedEquiv k ((.inl false,0),0)

theorem vertex_step (d : D k) :
    (data k).vertexRotation (directedEquiv k d) = directedEquiv k (face k d) := by
  change directedEquiv k (phi k ((directedEquiv k).symm (directedEquiv k d))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem one_rotation (k : ℕ) : VertexRotationCyclic (data k).toRotationSystem := by
  intro x y
  obtain ⟨⟨⟨v,p⟩,i⟩,rfl⟩ := (directedEquiv k).surjective x
  obtain ⟨⟨⟨w,q⟩,j⟩,rfl⟩ := (directedEquiv k).surjective y
  intro h
  change (height v,i) = (height w,j) at h
  obtain ⟨a,rfl⟩ := Prod.mk.inj h
  obtain rfl := height_inj a
  apply (permCongr_sameCycle_iff (directedEquiv k) (phi k) _ _).mpr
  exact BipyramidDarts.sameCycle_intertwine (finRotate 3) (phi k) (fun u => ((v,u),i))
    (fun u => by simp [phi,face,finRotate_apply]) (x := p) (y := q)
    (isCycle_finRotate.sameCycle (by simp) (by simp))

theorem face_step (d : D k) :
    (data k).toRotationSystem.phi (directedEquiv k d) = directedEquiv k (rho k turn d) := by
  change (data k).vertexRotation (directedEquiv k d).symm = _
  rw [reversal,vertex_step]
  rfl

theorem faces_eq (k : ℕ) :
    (data k).toRotationSystem.phi = (directedEquiv k).permCongr (rho k turn) := by
  apply Equiv.ext
  intro d
  obtain ⟨x,rfl⟩ := (directedEquiv k).surjective d
  rw [face_step]
  change _ = directedEquiv k (rho k turn ((directedEquiv k).symm (directedEquiv k x)))
  rw [Equiv.symm_apply_apply]

theorem same_face (d e : D k) :
    dartOrbitFace (data k).toRotationSystem (directedEquiv k d) =
      dartOrbitFace (data k).toRotationSystem (directedEquiv k e) ↔
      source k turn d = source k turn e := by
  have t : (data k).toRotationSystem.phi.SameCycle
      (directedEquiv k d) (directedEquiv k e) ↔ (rho k turn).SameCycle d e := by
    rw [faces_eq]
    exact permCongr_sameCycle_iff _ _ _ _
  refine ⟨fun h => ?_,fun h => Quotient.sound (t.mpr ?_)⟩
  · exact GoertzelV24StellarRotationSystem.vertOf_eq_of_rho_sameCycle
      (FiniteCylinder.system k) (t.mp (Quotient.exact h))
  exact cyclic k turn 0 FiniteCylinder.no_fixed FiniteCylinder.cyclic d e h

theorem two_sided (k : ℕ) : OrbitFacesTwoSided (data k).toRotationSystem := by
  intro x
  obtain ⟨d,rfl⟩ := (directedEquiv k).surjective x
  change _ ≠ dartOrbitFace (data k).toRotationSystem (directedEquiv k d).symm
  rw [reversal,Ne,same_face]
  exact no_self_loops k turn FiniteCylinder.no_fixed d

theorem onto (k : ℕ) : Function.Surjective (source k turn) := by
  rintro (⟨r,j⟩|b)
  · induction r using Fin.cases with
    | zero => exact ⟨((.inl false,1),j),rfl⟩
    | succ r => exact ⟨((.inr (false,r),2),j),rfl⟩
  cases b
  · exact ⟨((.inl false,0),0),rfl⟩
  exact ⟨((.inl true,0),0),rfl⟩

theorem count_faces (k : ℕ) :
    Fintype.card (OrbitFace (data k).toRotationSystem) = 6 * k + 14 := by
  choose d h using onto k
  let f := fun v => dartOrbitFace (data k).toRotationSystem (directedEquiv k (d v))
  have b : Function.Bijective f := by
    constructor
    · intro i j e
      exact (h i).symm.trans (((same_face _ _).mp e).trans (h j))
    intro F
    obtain ⟨x,rfl⟩ := exists_dartOrbitFace_eq _ F
    obtain ⟨e,rfl⟩ := (directedEquiv k).surjective x
    exact ⟨_,(same_face _ _).mpr (h (source k turn e))⟩
  exact (Fintype.card_congr (Equiv.ofBijective f b)).symm.trans (FiniteCylinder.vertices k)

end
end FourColor.Augment.Local.Barrel
