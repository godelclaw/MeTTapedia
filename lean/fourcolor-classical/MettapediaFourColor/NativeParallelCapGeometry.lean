import MettapediaFourColor.NativeParallelCutSides
import MettapediaFourColor.NativeRotationFacialNormalization
import MettapediaFourColor.NativeLargeFacialNormalization

/-!
# Actual smaller normalized caps for a literal parallel-edge cut

The facial shore retains precisely its own edge occurrences. Its opposite
face is a digon; all original selected faces stay triangular. Connectedness
and inherited planarity therefore supply faithful triangular normalization.
The smaller cap has exact source labels and complete colouring transport.
-/
namespace FourColor.NativeParallelCapGeometry

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere CliqueSeparatorColouring NativeParallelCutSides

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (a b : R.D)
  (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
  (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))

local notation "s" => NativeFaceShores.left R (boundary R a) side
local notation "t" => NativeFaceShores.right R (boundary R a) side

def outer : NativeFaceSideRotation.Dart R side :=
  ⟨a,NativeFaceSideRotation.cut_kept R side (cut R a b) separates a (by simp [cut])⟩

abbrev raw := NativeFaceSideRotation.rotation R side (outer R a b side separates)
abbrev Form := NativeRotationFacialNormalization.Form (raw R a b side separates)

include geometry in
theorem cyclic : VertexRotationCyclic (raw R a b side separates) :=
  EulerianDartDeletion.cyclic R (NativeFaceSideRotation.keep R side)
    (NativeFaceSideRotation.closed R side) geometry (outer R a b side separates)

def graphIso : rotationPrimalGraph (raw R a b side separates) ≃g
    (rotationPrimalGraph R).induce (s : Set V) :=
  NativeFaceSideShore.graphIso R (boundary R a) side (cut R a b) separates
    (boundary_incident R a b) geometry (endpoints R a b source target)
    (boundary_edges R a b) (outer R a b side separates)

include source target geometry separates in
theorem connected : (rotationPrimalGraph (raw R a b side separates)).Connected := by
  apply (graphIso R a b source target geometry side separates).connected_iff.mpr
  apply CliqueShoreGeometry.connected_left _
    (shore_split R a b source target geometry side separates) geometry.connected
  rw [shared R a b source target geometry side separates]
  exact ⟨R.vertOf a,by simp [boundary]⟩

include source target geometry separates in
theorem euler : (Fintype.card (NativeFaceSideRotation.Vertex R side) : ℤ) -
    Fintype.card (EulerianDartDeletion.Edge R (NativeFaceSideRotation.keep R side)) +
      Fintype.card (OrbitFace (raw R a b side separates)) = 2 :=
  NativeFaceSidePlanarity.euler R side geometry (outer R a b side separates)
    (connected R a b source target geometry side separates)

include source target geometry separates in
theorem normalize (different : R.edgeOf a ≠ R.edgeOf b) :
    (rotationPrimalGraph (raw R a b side separates)).Colorable 4 ∨
      Nonempty (Form R a b side separates) := by
  have path := connected R a b source target geometry side separates
  apply NativeRotationFacialNormalization.normalize (raw R a b side separates)
    (InducedSphericalRotation.vertex_surjective _ path) path
    (cyclic R a b geometry side separates) (euler R a b source target geometry side separates)
  exact NativeFaceSideTwo.two_or_three R side (cut R a b) separates geometry
    (Finset.card_pair different)

include source target geometry separates in
theorem strict_darts : Nat.card (raw R a b side separates).D < Nat.card R.D := by
  have split := shore_split R a b source target geometry side separates
  obtain ⟨v,missing⟩ : ∃ v, v ∉ s := by
    by_contra none
    push Not at none
    have all := Finset.eq_univ_of_forall none
    have strict := split.left_strict
    rw [all] at strict
    exact lt_irrefl _ strict
  obtain ⟨x,label⟩ := vertex_surjective R geometry v
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact NativeFaceSideShore.strict_darts R (boundary R a) side (outer R a b side separates)
    x (label ▸ missing)

include source target geometry separates in
theorem degree_unchanged (v : NativeFaceSideRotation.Vertex R side)
    (outside : v.val ∉ boundary R a) :
    degree (raw R a b side separates) v = degree R v.val :=
  NativeFaceSideShore.degree_unchanged R (boundary R a) side (cut R a b) separates geometry
    (endpoints R a b source target) (outer R a b side separates) v outside

omit source target in
include geometry separates in
theorem large : 3 ≤ Fintype.card (NativeFaceSideRotation.Vertex R side) := by
  obtain ⟨d,selected⟩ : ∃ d : R.D, side (dartOrbitFace R d) := by
    rcases (separates a).mp (by simp [cut]) with forward | backward
    · exact ⟨a,forward.1⟩
    · exact ⟨R.alpha a,backward.1⟩
  let tri : Finset V := {R.vertOf d,R.vertOf (R.alpha d),R.vertOf (R.phi (R.phi d))}
  have first := TriangularFaceVertices.source_two_ne R geometry d
  have second : R.vertOf (R.phi (R.phi d)) ≠ R.vertOf (R.alpha d) := fun same =>
    TriangularFaceVertices.source_step_ne R (R.phi d)
      (same.trans (R.vert_phi_eq_vert_alpha d).symm)
  have count : tri.card = 3 := by
    have apart : R.vertOf d ∉ ({R.vertOf (R.alpha d),R.vertOf (R.phi (R.phi d))} : Finset V) :=
      by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using
        And.intro (R.no_self_loops d) first.symm
    change (insert (R.vertOf d)
      {R.vertOf (R.alpha d),R.vertOf (R.phi (R.phi d))} : Finset V).card = 3
    rw [Finset.card_insert_of_notMem apart,Finset.card_pair second.symm]
  have included : tri ⊆ s := by
    intro v member
    simp only [tri,Finset.mem_insert,Finset.mem_singleton] at member
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Or.inr ?_⟩
    rcases member with rfl | rfl | rfl
    · exact ⟨d,rfl,selected⟩
    · exact ⟨R.phi d,R.vert_phi_eq_vert_alpha d,
        by simpa only [dartOrbitFace_phi_eq] using selected⟩
    · exact ⟨R.phi (R.phi d),rfl,
        by simpa only [dartOrbitFace_phi_eq] using selected⟩
  have bound := Finset.card_le_card included
  have same : Fintype.card (NativeFaceSideRotation.Vertex R side) = (s).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr
      (NativeFaceSideShore.vertexEquiv R (boundary R a) side (cut R a b) separates
        (boundary_incident R a b))
  omega

include source target geometry separates in
theorem form (different : R.edgeOf a ≠ R.edgeOf b) : Nonempty (Form R a b side separates) := by
  let S := raw R a b side separates
  have path := connected R a b source target geometry side separates
  exact NativeLargeFacialNormalization.supplied (rotationPrimalGraph S)
    (large R a b geometry side separates)
    (NativeRotationFacialNormalization.carrier S) S.vertOf
    (NativeRotationFacialNormalization.label_constant S)
    (InducedSphericalRotation.vertex_surjective _ path)
    (NativeRotationFacialNormalization.faithful S (cyclic R a b geometry side separates))
    (fun _ _ => Iff.rfl) ⟨S.alpha_involutive,S.alpha_fixfree⟩
    (NativeRotationFacialNormalization.loopless S)
    (NativeRotationFacialNormalization.connected S path (cyclic R a b geometry side separates))
    (SourceConstruction.sourceMap_planar_of_vertexCovered
      (InducedSphericalRotation.vertex_surjective _ path)
      (cyclic R a b geometry side separates) path
      (euler R a b source target geometry side separates))
    (NativeFaceSideTwo.two_or_three R side (cut R a b) separates geometry
      (Finset.card_pair different))

end
end FourColor.NativeParallelCapGeometry
