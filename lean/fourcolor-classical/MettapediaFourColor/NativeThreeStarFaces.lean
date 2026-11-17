import MettapediaFourColor.NativeThreeStar

/-!
# Literal facial transport across three-valent deletion

The three old incident triangles become the one complete rim triangle.
Every other facial step stays unchanged. The vertex rotation is the
actual first return on the retained original darts.
-/
namespace FourColor.NativeThreeStar

open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24FaceOrbitIncidence
open EulerianSphere EulerianDartGeometry PermutationFirstReturnRestriction

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance]
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3)

local notation "S" => reduced R d geometry three
include geometry three

theorem native_face_rim (i : Fin 3) :
    (S).phi (rimDart R d geometry three i) = rimDart R d geometry three (i-1) := by
  let x : EulerianDartDeletion.Dart R (keep R d) :=
    ⟨R.alpha (rim R d i),keep_closed R d _ (keep_rim R d geometry three i)⟩
  let y := rimDart R d geometry three (i-1)
  have step : R.rho x.val = reverse R d (i-1) := face_rim R d geometry three i
  have arc : ReturnArc R.rho (keep R d) x.val y.val 2 := by
    refine ⟨by omega,?_,?_⟩
    · change R.rho (R.rho x.val) = rim R d (i-1)
      rw [step]
      rfl
    · intro j positive bound
      have one : j = 1 := by omega
      rw [one,pow_one,step]
      intro retained
      exact retained.2 (by simp [reverse,R.alpha_involutive,spoke_source])
  apply Subtype.ext
  exact congrArg Subtype.val (nextHit_eq_of_returnArc R.rho (keep R d) x y arc)

theorem old_face_kept (x : EulerianDartDeletion.Dart R (keep R d))
    (outside : ∀ i, x.val ≠ rim R d i) : keep R d (R.phi x.val) := by
  constructor
  · change R.vertOf (R.rho (R.alpha x.val)) ≠ R.vertOf d
    rw [R.vert_rho]
    exact x.property.2
  · intro target
    obtain ⟨i,same⟩ := hub_dart R d geometry three (R.alpha (R.phi x.val)) target
    have reverseEq : reverse R d i = R.phi x.val :=
      (congrArg R.alpha same).trans (R.alpha_involutive (R.phi x.val))
    have previous : R.phi (rim R d (i+1)) = reverse R d i := by
      have link := face_rim R d geometry three (i+1)
      have cancel : (i+1)-1 = i := by omega
      simpa only [cancel] using link
    exact outside (i+1) (R.phi.injective (reverseEq.symm.trans previous.symm))

omit geometry three in
theorem old_face_outside (x : EulerianDartDeletion.Dart R (keep R d)) :
    ∀ i, R.phi x.val ≠ rim R d i := by
  intro i same
  have equal : x.val = spoke R d i := R.phi.injective same
  exact x.property.1 ((congrArg R.vertOf equal).trans (spoke_source R d i))

theorem native_face_outside (x : EulerianDartDeletion.Dart R (keep R d))
    (outside : ∀ i, x.val ≠ rim R d i) : ((S).phi x).val = R.phi x.val := by
  let across : EulerianDartDeletion.Dart R (keep R d) :=
    ⟨R.alpha x.val,keep_closed R d _ x.property⟩
  exact nextHit_apply_of_step R.rho (keep R d) across
    (old_face_kept R d geometry three x outside)

theorem face_cube (x : (S).D) : (S).phi ((S).phi ((S).phi x)) = x := by
  by_cases hit : ∃ i, x.val = rim R d i
  · obtain ⟨i,same⟩ := hit
    have equal : x = rimDart R d geometry three i := Subtype.ext same
    rw [equal]
    simp only [native_face_rim]
    fin_cases i <;> rfl
  · have outside : ∀ i, x.val ≠ rim R d i := fun i same => hit ⟨i,same⟩
    have first := native_face_outside R d geometry three x outside
    have next (i : Fin 3) : ((S).phi x).val ≠ rim R d i := by
      rw [first]
      exact old_face_outside R d x i
    have second := native_face_outside R d geometry three ((S).phi x) next
    have nextNext (i : Fin 3) : ((S).phi ((S).phi x)).val ≠ rim R d i := by
      rw [second]
      exact old_face_outside R d ((S).phi x) i
    have third := native_face_outside R d geometry three ((S).phi ((S).phi x)) nextNext
    rw [second,first,triangular R geometry] at third
    exact Subtype.ext third

theorem triangles_reduced : ∀ f : OrbitFace S, (orbitFaceDarts S f).card = 3 :=
  triangles_of_cube S (face_cube R d geometry three)

end
end FourColor.NativeThreeStar
