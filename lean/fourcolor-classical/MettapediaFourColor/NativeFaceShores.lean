import MettapediaFourColor.NativeParallelFaceCut
import MettapediaFourColor.CliqueShoreGeometry

/-!
# Vertex shores from a literal native face cut

Outside the cut endpoints, all incident face observations agree. This
constructs the actual induced shores and excludes cross edges. The argument
uses literal darts throughout, including at parallel boundary edges.
-/
namespace FourColor.NativeFaceShores

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open CliqueSeparatorColouring EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)
  (boundary : Finset V) (cut : Finset E) (side : OrbitFace R → Prop)
  (endpoint : ∀ d : R.D, R.edgeOf d ∈ cut → R.vertOf d ∈ boundary)
  (separates : ∀ d : R.D, R.edgeOf d ∈ cut ↔
    (side (dartOrbitFace R d) ∧ ¬ side (dartOrbitFace R (R.alpha d))) ∨
    (side (dartOrbitFace R (R.alpha d)) ∧ ¬ side (dartOrbitFace R d)))

def left : Finset V := Finset.univ.filter (fun v => v ∈ boundary ∨
  ∃ d : R.D, R.vertOf d = v ∧ side (dartOrbitFace R d))
def right : Finset V := Finset.univ.filter (fun v => v ∈ boundary ∨
  ∃ d : R.D, R.vertOf d = v ∧ ¬ side (dartOrbitFace R d))

include separates in
theorem off_edge (d : R.D) (absent : R.edgeOf d ∉ cut) :
    side (dartOrbitFace R d) ↔ side (dartOrbitFace R (R.alpha d)) := by
  have missing := (separates d).not.mp absent
  by_cases a : side (dartOrbitFace R d) <;>
    by_cases b : side (dartOrbitFace R (R.alpha d)) <;> simp_all

include endpoint separates in
theorem off_rho (d : R.D) (outside : R.vertOf d ∉ boundary) :
    side (dartOrbitFace R (R.rho d)) ↔ side (dartOrbitFace R d) := by
  have absent : R.edgeOf d ∉ cut := fun member => outside (endpoint d member)
  have face := dartOrbitFace_phi_eq R (R.alpha d)
  change dartOrbitFace R (R.rho (R.alpha (R.alpha d))) = _ at face
  rw [R.alpha_involutive] at face
  rw [face]
  exact (off_edge R cut side separates d absent).symm

include geometry endpoint separates in
theorem constant (d e : R.D) (same : R.vertOf d = R.vertOf e)
    (outside : R.vertOf d ∉ boundary) :
    side (dartOrbitFace R d) ↔ side (dartOrbitFace R e) := by
  obtain ⟨n,rfl⟩ := (geometry.cyclic d e same).exists_nat_pow_eq
  clear same
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    have source := EulerianDartDeletion.vertex_pow R n d
    exact ih.trans
      (off_rho R boundary cut side endpoint separates _ (source ▸ outside)).symm

include geometry endpoint separates in
theorem intersection : left R boundary side ∩ right R boundary side = boundary := by
  ext v
  simp only [left,right,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,k⟩
    by_contra outside
    obtain ⟨d,hd,inside⟩ := h.resolve_left outside
    obtain ⟨e,he,notInside⟩ := k.resolve_left outside
    exact notInside ((constant R geometry boundary cut side endpoint separates d e
      (hd.trans he.symm) (hd ▸ outside)).mp inside)
  · intro member
    exact ⟨Or.inl member,Or.inl member⟩

include geometry in
theorem cover : left R boundary side ∪ right R boundary side = Finset.univ := by
  ext v
  simp only [Finset.mem_union,Finset.mem_univ,iff_true,left,right,Finset.mem_filter,true_and]
  obtain ⟨d,source⟩ := vertex_surjective R geometry v
  by_cases inside : side (dartOrbitFace R d)
  · exact Or.inl (Or.inr ⟨d,source,inside⟩)
  · exact Or.inr (Or.inr ⟨d,source,inside⟩)

include geometry endpoint separates in
theorem no_cross {u v : V} (ul : u ∈ left R boundary side)
    (ur : u ∉ right R boundary side) (vr : v ∈ right R boundary side)
    (vl : v ∉ left R boundary side) : ¬ (rotationPrimalGraph R).Adj u v := by
  have outsideU : u ∉ boundary := fun member => ur (by simp [right,member])
  have outsideV : v ∉ boundary := fun member => vl (by simp [left,member])
  obtain ⟨a,sourceA,inside⟩ := ((Finset.mem_filter.mp ul).2).resolve_left outsideU
  obtain ⟨b,sourceB,notInside⟩ := ((Finset.mem_filter.mp vr).2).resolve_left outsideV
  rintro ⟨d,source,target⟩
  have di := (constant R geometry boundary cut side endpoint separates a d
    (sourceA.trans source.symm) (sourceA ▸ outsideU)).mp inside
  have de := (constant R geometry boundary cut side endpoint separates b (R.alpha d)
    (sourceB.trans target.symm) (sourceB ▸ outsideV)).not.mp notInside
  exact outsideU (source ▸ endpoint d ((separates d).mpr (Or.inl ⟨di,de⟩)))

include geometry endpoint separates in
theorem left_iff (d : R.D) (outside : R.vertOf d ∉ boundary) :
    R.vertOf d ∈ left R boundary side ↔ side (dartOrbitFace R d) := by
  constructor
  · intro member
    obtain ⟨e,source,inside⟩ := ((Finset.mem_filter.mp member).2).resolve_left outside
    exact (constant R geometry boundary cut side endpoint separates e d source
      (source ▸ outside)).mp inside
  · intro inside
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨d,rfl,inside⟩⟩

include geometry endpoint separates in
theorem right_iff (d : R.D) (outside : R.vertOf d ∉ boundary) :
    R.vertOf d ∈ right R boundary side ↔ ¬ side (dartOrbitFace R d) := by
  constructor
  · intro member
    obtain ⟨e,source,notInside⟩ := ((Finset.mem_filter.mp member).2).resolve_left outside
    exact (constant R geometry boundary cut side endpoint separates e d source
      (source ▸ outside)).not.mp notInside
  · intro notInside
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨d,rfl,notInside⟩⟩

include geometry endpoint separates in
theorem proper_split (clique : (rotationPrimalGraph R).IsClique (boundary : Set V))
    (small : boundary.card ≤ 3) (a b : R.D)
    (aoff : R.vertOf a ∉ boundary) (boff : R.vertOf b ∉ boundary)
    (inside : side (dartOrbitFace R a)) (outside : ¬ side (dartOrbitFace R b)) :
    Split (rotationPrimalGraph R) Finset.univ (left R boundary side) (right R boundary side) := by
  have missingLeft : R.vertOf b ∉ left R boundary side := fun member =>
    outside ((left_iff R geometry boundary cut side endpoint separates b boff).mp member)
  have missingRight : R.vertOf a ∉ right R boundary side := fun member =>
    ((right_iff R geometry boundary cut side endpoint separates a aoff).mp member) inside
  refine ⟨Finset.subset_univ _,Finset.subset_univ _,cover R geometry boundary side,
    ?_,?_,?_,?_,?_⟩
  · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,fun same => missingLeft (same.symm ▸ Finset.mem_univ _)⟩)
  · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,fun same => missingRight (same.symm ▸ Finset.mem_univ _)⟩)
  · simpa only [intersection R geometry boundary cut side endpoint separates] using clique
  · simpa only [intersection R geometry boundary cut side endpoint separates] using small
  · intro u v ul ur vr vl
    exact no_cross R geometry boundary cut side endpoint separates ul ur vr vl

end
end FourColor.NativeFaceShores
