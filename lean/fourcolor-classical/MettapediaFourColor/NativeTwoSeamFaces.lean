import MettapediaFourColor.NativeTwoSeamReduction

/-!
# Original facial triangles survive on their actual side

First return agrees with the original facial step on every retained face
on the selected side. Any retained dart from the other side belongs to one
of the two literal seam edges. Parallel edge occurrences are not merged.
-/
namespace FourColor.NativeTwoSeamFaces

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24SeamFaceArc
open EulerianSphere EulerianFourStar CliqueSeparatorColouring
open PermutationFirstReturnRestriction

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4)
  (repeated : neighbour R d 0 = neighbour R d 2)
  (side : OrbitFace R → Prop) (separates : NativeRepeatedCoreSplit.Cut R d side)

local notation "s" => NativeFaceShores.left R (NativeRepeatedCoreSplit.boundary R d) side

def facial : Perm (NativeInducedShore.Dart R s) :=
  nextHitPerm R.rho (NativeInducedShore.keep R s) *
    EulerianDartDeletion.edge R (NativeInducedShore.keep R s) (NativeInducedShore.closed R s)

theorem facial_eq (outer : NativeInducedShore.Dart R s) : facial R d side =
    (NativeInducedShore.rotation R s outer).phi := rfl

include geometry four in
theorem exists_spoke (x : R.D) (source : R.vertOf x = R.vertOf d) :
    ∃ i : Fin 4, spoke R d i = x := by
  have root : d ∈ R.dartsAt (R.vertOf d) := by simp [RotationSystem.dartsAt]
  have member : x ∈ R.dartsAt (R.vertOf d) := by simp [RotationSystem.dartsAt,source]
  obtain ⟨k,bound,value⟩ := (EulerianDartGeometry.vertex_cycle R geometry _).exists_pow_eq
    root member
  change k < degree R (R.vertOf d) at bound
  rw [four] at bound
  exact ⟨⟨k,bound⟩,value⟩

include geometry four repeated in
theorem hub_core_edge (x : R.D) (source : R.vertOf x = R.vertOf d)
    (target : R.vertOf (R.alpha x) = neighbour R d 0) :
    R.edgeOf x ∈ NativeRepeatedCoreSplit.cut R d := by
  obtain ⟨i,value⟩ := exists_spoke R d geometry four x source
  rw [← value] at target ⊢
  change neighbour R d i = neighbour R d 0 at target
  fin_cases i
  · simp [NativeRepeatedCoreSplit.cut]
  · exact (consecutive_distinct R d geometry four 1 target).elim
  · simp [NativeRepeatedCoreSplit.cut]
  · have different : neighbour R d 3 ≠ neighbour R d 2 :=
      consecutive_distinct R d geometry four 3
    exact (different (target.trans repeated)).elim

theorem side_member (x : R.D) (inside : side (dartOrbitFace R x)) : R.vertOf x ∈ s :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨x,rfl,inside⟩⟩

theorem side_kept (x : R.D) (inside : side (dartOrbitFace R x)) :
    NativeInducedShore.keep R s x := by
  refine ⟨side_member R d side x inside,?_⟩
  have next : side (dartOrbitFace R (R.phi x)) := by
    simpa only [dartOrbitFace_phi_eq] using inside
  have member := side_member R d side (R.phi x) next
  change R.vertOf (R.rho (R.alpha x)) ∈ s at member
  simpa only [R.vert_rho] using member

theorem face_step (outer : NativeInducedShore.Dart R s) (x : NativeInducedShore.Dart R s)
    (inside : side (dartOrbitFace R x.val)) :
    (NativeInducedShore.rotation R s outer).phi x =
      ⟨R.phi x.val,side_kept R d side _
        (by simpa only [dartOrbitFace_phi_eq] using inside)⟩ := by
  apply Subtype.ext
  change (nextHitPerm R.rho (NativeInducedShore.keep R s)
    ⟨R.alpha x.val,NativeInducedShore.closed R s x.val x.property⟩).val = R.phi x.val
  apply nextHit_apply_of_step
  change NativeInducedShore.keep R s (R.phi x.val)
  exact side_kept R d side (R.phi x.val)
    (by simpa only [dartOrbitFace_phi_eq] using inside)

theorem facial_step (x : NativeInducedShore.Dart R s)
    (inside : side (dartOrbitFace R x.val)) :
    facial R d side x = ⟨R.phi x.val,side_kept R d side _
      (by simpa only [dartOrbitFace_phi_eq] using inside)⟩ := by
  apply Subtype.ext
  change (nextHitPerm R.rho (NativeInducedShore.keep R s)
    ⟨R.alpha x.val,NativeInducedShore.closed R s x.val x.property⟩).val = R.phi x.val
  apply nextHit_apply_of_step
  change NativeInducedShore.keep R s (R.phi x.val)
  exact side_kept R d side (R.phi x.val)
    (by simpa only [dartOrbitFace_phi_eq] using inside)

include geometry four repeated separates in
theorem opposite_is_seam (x : NativeInducedShore.Dart R s)
    (outside : ¬ side (dartOrbitFace R x.val)) :
    R.edgeOf x.val ∈ NativeRepeatedCoreSplit.cut R d := by
  by_contra absent
  have same := NativeFaceShores.off_edge R (NativeRepeatedCoreSplit.cut R d) side
    separates x.val absent
  have sourceBoundary : R.vertOf x.val ∈ NativeRepeatedCoreSplit.boundary R d := by
    by_contra off
    exact outside ((NativeFaceShores.left_iff R geometry
      (NativeRepeatedCoreSplit.boundary R d) (NativeRepeatedCoreSplit.cut R d) side
      (NativeRepeatedCoreSplit.endpoints R d repeated) separates x.val off).mp x.property.1)
  have targetBoundary : R.vertOf (R.alpha x.val) ∈ NativeRepeatedCoreSplit.boundary R d := by
    by_contra off
    have inside := (NativeFaceShores.left_iff R geometry
      (NativeRepeatedCoreSplit.boundary R d) (NativeRepeatedCoreSplit.cut R d) side
      (NativeRepeatedCoreSplit.endpoints R d repeated) separates (R.alpha x.val) off).mp
        x.property.2
    exact outside (same.mpr inside)
  have endpointCases (v : V) (member : v ∈ NativeRepeatedCoreSplit.boundary R d) :
      v = R.vertOf d ∨ v = neighbour R d 0 := by
    simpa only [NativeRepeatedCoreSplit.boundary,Finset.mem_insert,Finset.mem_singleton]
      using member
  rcases endpointCases _ sourceBoundary with source | source <;>
    rcases endpointCases _ targetBoundary with target | target
  · exact R.no_self_loops x.val (source.trans target.symm)
  · exact absent (hub_core_edge R d geometry four repeated x.val source target)
  · apply absent
    have value := hub_core_edge R d geometry four repeated (R.alpha x.val) target
      (by simpa only [R.alpha_involutive] using source)
    simpa only [R.edge_alpha] using value
  · exact R.no_self_loops x.val (source.trans target.symm)

end
end FourColor.NativeTwoSeamFaces
