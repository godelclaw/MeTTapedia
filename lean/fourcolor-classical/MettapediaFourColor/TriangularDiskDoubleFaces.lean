import MettapediaFourColor.TriangularDiskDoubleDarts

/-!
# Actual faces and front-sheet reconstruction in a disk double

Triangularity is inherited from the nonouter source faces. Every original
edge having an inner incident face is preserved by the front map, including
boundary edges glued to the back sheet. Vertex coverage is supplied by
original inner corners, without a colouring assumption.
-/
namespace FourColor.TriangularDiskDouble
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24HexFaceRungType

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

theorem inner_cube
    (triangles : ∀ f : OrbitFace R, f ≠ outer R → (orbitFaceDarts R f).card = 3)
    (d : Inner R) : innerPhi R (innerPhi R (innerPhi R d)) = d := by
  have count : (R.faceOrbit d.val).card = 3 := by
    rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact triangles _ d.property
  have period := (faceOrbit_isCycleOn R d.val).pow_card_apply (R.mem_faceOrbit_self d.val)
  rw [count] at period
  apply Subtype.ext
  change R.phi (R.phi (R.phi d.val)) = d.val
  simpa only [pow_succ,Perm.mul_apply,pow_zero,Perm.one_apply] using period

theorem face_cube
    (triangles : ∀ f : OrbitFace R, f ≠ outer R → (orbitFaceDarts R f).card = 3)
    (d : Dart R) : face R (face R (face R d)) = d := by
  have period : (innerPhi R)^3 = 1 := by
    apply Equiv.ext
    intro q
    simpa only [pow_succ,Perm.mul_apply,pow_zero,Perm.one_apply] using inner_cube R triangles q
  have inverse_period : ((innerPhi R)⁻¹)^3 = 1 := by
    rw [inv_pow,period,inv_one]
  rcases d with ⟨side,d⟩
  cases side
  · exact Prod.ext rfl (inner_cube R triangles d)
  · change (true,(innerPhi R).symm ((innerPhi R).symm ((innerPhi R).symm d))) = (true,d)
    have same := congrArg (fun p : Perm (Inner R) => p d) inverse_period
    apply Prod.ext
    · rfl
    · simpa only [face,↓reduceIte,pow_succ,Perm.mul_apply,pow_zero,Perm.one_apply,
        Perm.inv_def] using same

theorem native_triangles (root : Inner R)
    (triangles : ∀ f : OrbitFace R, f ≠ outer R → (orbitFaceDarts R f).card = 3) :
    ∀ f : OrbitFace (system R root), (orbitFaceDarts (system R root) f).card = 3 := by
  apply EulerianDartGeometry.triangles_of_cube
  intro d
  rw [native_face,native_face,native_face]
  exact face_cube R triangles d

theorem front_edge (root : Inner R) (d : Inner R) :
    (rotationPrimalGraph (system R root)).Adj
      (place R false (R.vertOf d.val)) (place R false (R.vertOf (R.alpha d.val))) := by
  refine ⟨(false,d),rfl,?_⟩
  change source R (flip R (false,d)) = _
  by_cases h : exposed R d
  · simp only [flip,dif_pos h,Bool.not_false,source]
    rw [source_phi]
    exact place_boundary R true false _ ⟨R.alpha d.val,h,rfl⟩
  · simp only [flip,dif_neg h,source]

def frontHom (root : Inner R)
    (edges : ∀ d : R.D, dartOrbitFace R d ≠ outer R ∨
      dartOrbitFace R (R.alpha d) ≠ outer R) :
    rotationPrimalGraph R →g rotationPrimalGraph (system R root) where
  toFun := place R false
  map_rel' := by
    rintro v w ⟨d,rfl,rfl⟩
    rcases edges d with left | right
    · exact front_edge R root ⟨d,left⟩
    · have edge := (front_edge R root ⟨R.alpha d,right⟩).symm
      simpa only [R.alpha_involutive] using edge

theorem covered (root : Inner R)
    (corners : Function.Surjective (fun d : Inner R => R.vertOf d.val)) :
    Function.Surjective (system R root).vertOf := by
  intro v
  rcases v with ⟨side,v⟩ | v
  · obtain ⟨d,same⟩ := corners v.val
    change R.vertOf d.val = v.val at same
    cases side
    · refine ⟨(false,d),?_⟩
      change place R false (R.vertOf d.val) = .inl (false,v)
      rw [same]
      simp [place,v.property]
    · refine ⟨(true,(innerPhi R).symm d),?_⟩
      change place R true (R.vertOf (R.phi ((innerPhi R).symm d).val)) = .inl (true,v)
      rw [phi_inv_val,Equiv.apply_symm_apply,same]
      simp [place,v.property]
  · obtain ⟨d,same⟩ := corners v.val
    change R.vertOf d.val = v.val at same
    refine ⟨(false,d),?_⟩
    change place R false (R.vertOf d.val) = .inr v
    rw [same]
    simp [place,v.property]

def pullback {A : Type*} (root : Inner R)
    (edges : ∀ d : R.D, dartOrbitFace R d ≠ outer R ∨
      dartOrbitFace R (R.alpha d) ≠ outer R)
    (C : (rotationPrimalGraph (system R root)).Coloring A) :
    (rotationPrimalGraph R).Coloring A :=
  .mk (fun v => C (place R false v))
    (fun edge => C.valid ((frontHom R root edges).map_adj edge))

end
end FourColor.TriangularDiskDouble
