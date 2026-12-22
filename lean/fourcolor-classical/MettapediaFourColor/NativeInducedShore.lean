import MettapediaFourColor.NativeRepeatedCoreSplit

/-!
# Literal induced native shores

Every whole ambient edge whose endpoints lie in the shore is retained.
First return preserves the actual cyclic vertex order. The computed graph
is the induced shore graph, while parallel edges retain separate labels.
Connected shores inherit spherical Euler equality from the source sphere.
This does not assert triangularity of the new boundary face.
-/
namespace FourColor.NativeInducedShore

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24SeamFaceArc GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24MapEulerBound GoertzelV24InvolutionEdgeList
open GoertzelV24RotationMultigraphAdapter
open GoertzelV24PermutationOrbitSurgery PlanarMapBoundaryRestriction
open GoertzelV24ConnectedMapEulerBound
open GoertzelV24StellarDualStructure
open EulerianSphere EmbeddedPermutationCore EmbeddedCorePlanarity
open PermutationFirstReturnRestriction

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (s : Finset V)

def keep (d : R.D) : Prop := R.vertOf d ∈ s ∧ R.vertOf (R.alpha d) ∈ s

theorem closed (d : R.D) (member : keep R s d) : keep R s (R.alpha d) := by
  simpa only [keep,R.alpha_involutive] using member.symm

abbrev Vertex := EulerianDartDeletion.Vertex R (keep R s)
abbrev Dart := EulerianDartDeletion.Dart R (keep R s)

def embedding : Dart R s ↪ R.D := ⟨Subtype.val,Subtype.val_injective⟩

theorem returnCode_subtype : returnCode R.rho (embedding R s) =
    nextHitPerm R.rho (keep R s) := by
  apply Equiv.ext
  intro x
  let e := embedding R s
  let p := R.rho
  let mark := e.toEquivRange x
  let n := firstPositiveHitTime p (· ∈ Set.range e) mark.val mark.property
  have range_iff (y : R.D) : y ∈ Set.range e ↔ keep R s y := by
    constructor
    · rintro ⟨z,rfl⟩
      exact z.property
    · intro hy
      exact ⟨⟨y,hy⟩,rfl⟩
  symm
  apply nextHit_eq_of_returnArc p (keep R s) x (returnCode p e x)
  refine ⟨firstPositiveHitTime_pos p (· ∈ Set.range e) mark.val mark.property,?_,?_⟩
  · exact (returnCode_apply p e x).symm
  · intro i positive early member
    exact not_hit_before_firstPositiveHitTime p (· ∈ Set.range e) mark.val mark.property
      positive early ((range_iff _).mpr member)

abbrev rotation (outer : Dart R s) :=
  EulerianDartDeletion.rotation R (keep R s) (closed R s) outer

def vertexEquiv
    (incident : ∀ v ∈ s, ∃ d : R.D, R.vertOf d = v ∧ R.vertOf (R.alpha d) ∈ s) :
    Vertex R s ≃ ↥s where
  toFun v := ⟨v.val,by
    obtain ⟨d,hd,source⟩ := v.property
    exact source ▸ hd.1⟩
  invFun v := ⟨v.val,by
    obtain ⟨d,source,target⟩ := incident v.val v.property
    exact ⟨d,⟨source ▸ v.property,target⟩,source⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def graphIso (outer : Dart R s)
    (incident : ∀ v ∈ s, ∃ d : R.D, R.vertOf d = v ∧ R.vertOf (R.alpha d) ∈ s) :
    rotationPrimalGraph (rotation R s outer) ≃g (rotationPrimalGraph R).induce (s : Set V) where
  toEquiv := vertexEquiv R s incident
  map_rel_iff' := by
    intro u v
    constructor
    · rintro ⟨d,source,target⟩
      exact ⟨⟨d,⟨source ▸ (vertexEquiv R s incident u).property,
        target ▸ (vertexEquiv R s incident v).property⟩⟩,
        Subtype.ext source,Subtype.ext target⟩
    · rintro ⟨d,source,target⟩
      exact ⟨d.val,congrArg Subtype.val source,congrArg Subtype.val target⟩

theorem connected (outer : Dart R s)
    (incident : ∀ v ∈ s, ∃ d : R.D, R.vertOf d = v ∧ R.vertOf (R.alpha d) ∈ s)
    (connected : ((rotationPrimalGraph R).induce (s : Set V)).Connected) :
    (rotationPrimalGraph (rotation R s outer)).Connected :=
  (graphIso R s outer incident).connected_iff.mpr connected

theorem euler (geometry : Geometry R) (outer : Dart R s)
    (incident : ∀ v ∈ s, ∃ d : R.D, R.vertOf d = v ∧ R.vertOf (R.alpha d) ∈ s)
    (shoreConnected : ((rotationPrimalGraph R).induce (s : Set V)).Connected) :
    (Fintype.card (Vertex R s) : ℤ) -
      Fintype.card (EulerianDartDeletion.Edge R (keep R s)) +
        Fintype.card (OrbitFace (rotation R s outer)) = 2 := by
  let S := rotation R s outer
  let edges := edgeList S.alpha
  have product : swapProduct edges = S.alpha := swapProduct_edgeList _ S.alpha_involutive
  have count : edges.length = Fintype.card (EulerianDartDeletion.Edge R (keep R s)) := by
    rw [length_edgeList_eq_orbitCount S.alpha S.alpha_involutive S.alpha_fixfree,
      orbitCount_alpha_eq_card_edge S]
  have plane : PlaneEdges S.rho edges := by
    have ambient := EulerianSpherePlanarity.embedded R geometry (embedding R s) edges
      (by intro i; rw [product]; rfl)
      (by rw [count]; exact S.card_darts_eq_twice_card_edges.symm)
      (edgeList_fst_ne_snd S.alpha)
    have inherited := plane_return R.rho (embedding R s) edges
      (edgeList_fst_ne_snd S.alpha) ambient
    rw [returnCode_subtype] at inherited
    exact inherited
  exact InducedSphericalRotation.euler_of_plane S
    (connected R s outer incident shoreConnected)
    (EulerianDartDeletion.cyclic R (keep R s) (closed R s) geometry outer)
    edges product count plane

theorem strict_darts (outer : Dart R s) (removed : R.D) (outside : R.vertOf removed ∉ s) :
    Fintype.card (rotation R s outer).D < Fintype.card R.D :=
  EulerianDartDeletion.strict_darts R (keep R s) (closed R s) outer removed
    (fun member => outside member.1)

theorem degree_unchanged (outer : Dart R s) (v : Vertex R s)
    (full : ∀ d : R.D, R.vertOf d = v.val → R.vertOf (R.alpha d) ∈ s) :
    degree (rotation R s outer) v = degree R v.val := by
  change degree (EulerianDartDeletion.rotation R (keep R s) (closed R s) outer) v = _
  rw [EulerianDartDeletion.degree_eq]
  unfold EulerianSphere.degree RotationSystem.dartsAt
  congr 1
  ext d
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · exact And.right
  · intro source
    obtain ⟨e,he,label⟩ := v.property
    exact ⟨⟨source ▸ (label ▸ he.1),full d source⟩,source⟩

end
end FourColor.NativeInducedShore
