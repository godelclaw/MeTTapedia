import MettapediaFourColor.NativeFaceSidePlanarity

/-!
# Native face-side shores retain the induced graph observation

Literal edge occurrences on the selected face side are retained. A deleted
boundary-parallel edge has both endpoints on the seam. When the actual cut
already supplies every seam adjacency, no graph adjacency is lost. Interior
native degrees are unchanged, independently of any colouring.
-/
namespace FourColor.NativeFaceSideShore

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeFaceSideRotation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (boundary : Finset V) (side : OrbitFace R → Prop)

theorem source_member (x : R.D) (kept : keep R side x) :
    R.vertOf x ∈ NativeFaceShores.left R boundary side := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,Or.inr ?_⟩
  rcases kept with inside | across
  · exact ⟨x,rfl,inside⟩
  · refine ⟨R.rho x,R.vert_rho x,?_⟩
    have face := dartOrbitFace_phi_eq R (R.alpha x)
    change dartOrbitFace R (R.rho (R.alpha (R.alpha x))) = _ at face
    rw [R.alpha_involutive] at face
    exact face.symm ▸ across

theorem member (v : Vertex R side) :
    v.val ∈ NativeFaceShores.left R boundary side := by
  obtain ⟨x,kept,label⟩ := v.property
  exact label ▸ source_member R boundary side x kept

variable (cut : Finset E) (separates : Cut R side cut)
  (boundaryIncident : ∀ v ∈ boundary, ∃ x : R.D, R.vertOf x = v ∧ R.edgeOf x ∈ cut)

include separates boundaryIncident in
theorem incident (v : V) (inside : v ∈ NativeFaceShores.left R boundary side) :
    ∃ x : R.D, R.vertOf x = v ∧ keep R side x := by
  rcases (Finset.mem_filter.mp inside).2 with seam | ⟨x,label,selected⟩
  · obtain ⟨x,label,onCut⟩ := boundaryIncident v seam
    exact ⟨x,label,cut_kept R side cut separates x onCut⟩
  · exact ⟨x,label,Or.inl selected⟩

include separates boundaryIncident in
def vertexEquiv : Vertex R side ≃ ↥(NativeFaceShores.left R boundary side) where
  toFun v := ⟨v.val,member R boundary side v⟩
  invFun v := ⟨v.val,by
    obtain ⟨x,label,kept⟩ := incident R boundary side cut separates boundaryIncident _ v.property
    exact ⟨x,kept,label⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (geometry : Geometry R)
  (endpoint : ∀ x : R.D, R.edgeOf x ∈ cut → R.vertOf x ∈ boundary)
  (boundaryEdges : ∀ u ∈ boundary, ∀ v ∈ boundary,
    (rotationPrimalGraph R).Adj u v →
      ∃ x : R.D, R.vertOf x = u ∧ R.vertOf (R.alpha x) = v ∧ R.edgeOf x ∈ cut)

include separates geometry endpoint boundaryEdges in
theorem adjacency (outer : Dart R side) (u v : Vertex R side) :
    (rotationPrimalGraph (rotation R side outer)).Adj u v ↔
      (rotationPrimalGraph R).Adj u.val v.val := by
  constructor
  · rintro ⟨x,source,target⟩
    exact ⟨x.val,congrArg Subtype.val source,congrArg Subtype.val target⟩
  · intro adjacent
    obtain ⟨x,source,target⟩ := adjacent
    by_cases kept : keep R side x
    · exact ⟨⟨x,kept⟩,Subtype.ext source,Subtype.ext target⟩
    · have leftSeam : u.val ∈ boundary := by
        by_contra outside
        have selected := (NativeFaceShores.left_iff R geometry boundary cut side endpoint
          separates x (source ▸ outside)).mp (source.symm ▸ member R boundary side u)
        exact kept (Or.inl selected)
      have rightSeam : v.val ∈ boundary := by
        by_contra outside
        have selected := (NativeFaceShores.left_iff R geometry boundary cut side endpoint
          separates (R.alpha x) (target ▸ outside)).mp
            (target.symm ▸ member R boundary side v)
        exact kept (Or.inr selected)
      obtain ⟨y,ys,yt,onCut⟩ := boundaryEdges _ leftSeam _ rightSeam ⟨x,source,target⟩
      exact ⟨⟨y,cut_kept R side cut separates y onCut⟩,Subtype.ext ys,Subtype.ext yt⟩

include separates boundaryIncident geometry endpoint boundaryEdges in
def graphIso (outer : Dart R side) :
    rotationPrimalGraph (rotation R side outer) ≃g
      (rotationPrimalGraph R).induce (NativeFaceShores.left R boundary side : Set V) where
  toEquiv := vertexEquiv R boundary side cut separates boundaryIncident
  map_rel_iff' := fun {u v} =>
    (adjacency R boundary side cut separates geometry endpoint boundaryEdges outer u v).symm

include separates geometry endpoint in
theorem full_interior (v : Vertex R side) (outside : v.val ∉ boundary)
    (x : R.D) (source : R.vertOf x = v.val) : keep R side x := by
  exact Or.inl ((NativeFaceShores.left_iff R geometry boundary cut side endpoint separates
    x (source ▸ outside)).mp (source.symm ▸ member R boundary side v))

include separates geometry endpoint in
theorem degree_unchanged (outer : Dart R side) (v : Vertex R side)
    (outside : v.val ∉ boundary) :
    degree (rotation R side outer) v = degree R v.val := by
  rw [EulerianDartDeletion.degree_eq]
  unfold EulerianSphere.degree RotationSystem.dartsAt
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · exact And.right
  · intro source
    exact ⟨full_interior R boundary side cut separates geometry endpoint v outside x source,source⟩

theorem degree_le (outer : Dart R side) (v : Vertex R side) :
    degree (rotation R side outer) v ≤ degree R v.val := by
  rw [EulerianDartDeletion.degree_eq]
  apply Finset.card_le_card
  intro x hx
  simpa only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and]
    using (Finset.mem_filter.mp hx).2.2

theorem strict_darts (outer : Dart R side) (x : R.D)
    (outside : R.vertOf x ∉ NativeFaceShores.left R boundary side) :
    Fintype.card (rotation R side outer).D < Fintype.card R.D :=
  EulerianDartDeletion.strict_darts R (keep R side) (closed R side) outer x
    (fun kept => outside (source_member R boundary side x kept))

end
end FourColor.NativeFaceSideShore
