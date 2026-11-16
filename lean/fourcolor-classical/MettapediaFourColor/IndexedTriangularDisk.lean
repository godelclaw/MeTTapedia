import MettapediaFourColor.TriangularDiskDoubleColouring

/-!
# Actual disk seams indexed by a common cyclic interface

The ports and exposed inner darts are geometric data of the original
rotation. Their complete enumeration and ordered endpoints are retained.
No colouring, boundary extension or output planarity is a field.
-/
namespace FourColor.IndexedTriangularDisk
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence TriangularDiskDouble

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

abbrev Exposed := {d : Inner R // exposed R d}

structure Cap (step : Perm I) where
  geometry : DiskGeometry R
  port : I ↪ V
  seam : I ≃ Exposed R
  source : ∀ i, R.vertOf (seam i).val.val = port i
  target : ∀ i, R.vertOf (R.alpha (seam i).val.val) = port (step i)

namespace Cap
variable {R} {step : Perm I} (C : Cap R step)

def seamDart (i : I) : Inner R := (C.seam i).val
def index (d : Inner R) (h : exposed R d) : I := C.seam.symm ⟨d,h⟩

@[simp] theorem seamDart_exposed (i : I) : exposed R (C.seamDart i) :=
  (C.seam i).property

@[simp] theorem index_seamDart (i : I) (h : exposed R (C.seamDart i)) :
    C.index (C.seamDart i) h = i := C.seam.symm_apply_apply i

@[simp] theorem seamDart_index (d : Inner R) (h : exposed R d) :
    C.seamDart (C.index d h) = d :=
  congrArg Subtype.val (C.seam.apply_symm_apply ⟨d,h⟩)

@[simp] theorem source_seam (i : I) : R.vertOf (C.seamDart i).val = C.port i := C.source i
@[simp] theorem target_seam (i : I) :
    R.vertOf (R.alpha (C.seamDart i).val) = C.port (step i) := C.target i

def outerEquiv : Exposed R ≃ OuterDart R where
  toFun d := ⟨R.alpha d.val.val,d.property⟩
  invFun d := ⟨⟨R.alpha d.val,
    (edges_have_inner_face R C.geometry.cyclic C.geometry.outer_simple C.geometry.minimum
      d.val).resolve_left (by exact fun wrong => wrong d.property)⟩,
    by simpa only [exposed,R.alpha_involutive] using d.property⟩
  left_inv d := by apply Subtype.ext; apply Subtype.ext; exact R.alpha_involutive d.val.val
  right_inv d := Subtype.ext (R.alpha_involutive d.val)

include C in
theorem outer_count [Fintype I] : (orbitFaceDarts R (outer R)).card = Fintype.card I := by
  rw [← outer_dart_count]
  exact Fintype.card_congr (C.seam.trans C.outerEquiv).symm

theorem port_boundary (i : I) : boundary R (C.port i) := by
  have ends := exposed_ends R (C.seamDart i) (C.seamDart_exposed i)
  simpa only [C.source_seam] using ends.1

theorem boundary_iff (v : V) : boundary R v ↔ ∃ i, C.port i = v := by
  constructor
  · rintro ⟨d,face,source⟩
    obtain ⟨i,same⟩ := (C.seam.trans C.outerEquiv).surjective ⟨d,face⟩
    have value : R.alpha (C.seamDart i).val = d := congrArg Subtype.val same
    refine ⟨step i,?_⟩
    rw [← C.target_seam,value]
    exact source
  · rintro ⟨i,rfl⟩
    exact C.port_boundary i

def reindex {J : Type*} (next : Perm J) (e : J ≃ I)
    (ordered : ∀ j, e (next j) = step (e j)) : Cap R next where
  geometry := C.geometry
  port := e.toEmbedding.trans C.port
  seam := e.trans C.seam
  source j := C.source (e j)
  target j := by
    change R.vertOf (R.alpha (C.seam (e j)).val.val) = C.port (e (next j))
    rw [C.target,ordered]

include C in
theorem noFixed (i : I) : step i ≠ i := by
  intro same
  have distinct := R.no_self_loops (C.seamDart i).val
  rw [C.source_seam,C.target_seam,same] at distinct
  exact distinct rfl

include C in
/-- The period is supplied by the actual complete outer face, and is
exactly its number of indexed ports. No permutation-order estimate is used. -/
theorem period [Fintype I] (i : I) : (step^[Fintype.card I]) i = i := by
  let rim := C.seam.trans C.outerEquiv
  have advance (j : I) : R.phi (rim j).val = (rim (step.symm j)).val := by
    have same : (⟨R.phi (rim j).val,
        (dartOrbitFace_phi_eq R _).trans (rim j).property⟩ : OuterDart R) =
        rim (step.symm j) := by
      apply C.geometry.outer_simple
      change R.vertOf (R.phi (R.alpha (C.seamDart j).val)) =
        R.vertOf (R.alpha (C.seamDart (step.symm j)).val)
      rw [source_phi,R.alpha_involutive,C.source_seam,C.target_seam,step.apply_symm_apply]
    exact congrArg Subtype.val same
  have transport (n : ℕ) : (R.phi : R.D → R.D)^[n] (rim i).val =
      (rim ((step.symm : I → I)^[n] i)).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,advance,Function.iterate_succ_apply']
  have count : (R.faceOrbit (rim i).val).card = Fintype.card I := by
    rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit,(rim i).property,C.outer_count]
  have returned := (GoertzelV24HexFaceRungType.faceOrbit_isCycleOn R (rim i).val).pow_card_apply
    (R.mem_faceOrbit_self (rim i).val)
  rw [count] at returned
  have backward : (step.symm ^ Fintype.card I) i = i := by
    apply rim.injective
    apply Subtype.ext
    rw [← Perm.iterate_eq_pow,← transport]
    simpa only [Perm.iterate_eq_pow] using returned
  have inverse : (step ^ Fintype.card I).symm i = i := by
    have same : step.symm ^ Fintype.card I = (step ^ Fintype.card I).symm := by
      change (step⁻¹)^Fintype.card I = (step^Fintype.card I)⁻¹
      exact inv_pow _ _
    rwa [same] at backward
  have forward := congrArg (step ^ Fintype.card I) inverse
  simpa only [Perm.iterate_eq_pow,Equiv.apply_symm_apply] using forward.symm

end Cap
end
end FourColor.IndexedTriangularDisk
