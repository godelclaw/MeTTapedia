import Mettapedia.GraphTheory.FourColor.RetainedShoreFaceReturn
import Mettapedia.GraphTheory.FourColor.CyclicCutFaceBudget

/-! # Capped port faces retain original cut-face incidences

A dart on a capped port face belongs to an original source face containing
an actual boundary dart. Otherwise the capped steps agree with the original
facial steps throughout that orbit and cannot reach a boundary stub.
This observation uses no colouring or facial-length classification.
-/

namespace Mettapedia.GraphTheory.FourColor.CappedPortFaceIncidence

open Equiv Equiv.Perm
open GoertzelV24RotationCutDartDecomposition GoertzelV24RetainedRegionBoundaryOrder
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24ComplementaryRegionBoundaryOrder
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (RS : RotationSystem V E) (keep : V → Prop)

theorem internal_step (d : RetainedDart RS keep)
    (inside : keep (RS.vertOf (RS.alpha d.val))) :
    (retainedCappedFacePerm RS keep d).val = RS.phi d.val := by
  rw [retainedCappedFacePerm, Perm.mul_apply]
  change RS.rho ((retainedCappedAlpha RS keep d).val) = RS.phi d.val
  rw [retainedCappedAlpha_apply_internal RS keep d inside, RotationSystem.phi_apply]

/-- Every retained incidence on a capped port face has an original face
that actually exits this vertex shore. The boundary witness belongs to
the original source rotation, rather than an auxiliary projected graph. -/
theorem touches_original_boundary
    (port : BoundaryDart RS keep) (d : RetainedDart RS keep)
    (same : (retainedCappedFacePerm RS keep).SameCycle port.val d) :
    ∃ b : BoundaryDart RS keep, RS.phi.SameCycle d.val b.val.val := by
  by_contra absent
  have internal (x : RetainedDart RS keep)
      (onFace : RS.phi.SameCycle d.val x.val) :
      keep (RS.vertOf (RS.alpha x.val)) := by
    by_contra outside
    exact absent ⟨⟨x, outside⟩, onFace⟩
  have original (n : Nat) : RS.phi.SameCycle d.val
      (((retainedCappedFacePerm RS keep) ^ n) d).val := by
    induction n with
    | zero => exact .refl _ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, internal_step RS keep _ (internal _ ih)]
      exact ih.trans ⟨1, by simp⟩
  obtain ⟨n, equal⟩ := same.symm.exists_nat_pow_eq
  have reached := original n
  rw [equal] at reached
  exact absent ⟨port, reached⟩

def touchedFaces : Finset (OrbitFace RS) :=
  Finset.univ.filter fun face => (orbitFaceSideTransitionDarts RS keep face).Nonempty

def innerDarts (face : OrbitFace RS) : Finset RS.D :=
  orbitFaceDarts RS face \ orbitFaceSideTransitionDarts RS keep face

def availableDarts : Finset RS.D :=
  (touchedFaces RS keep).biUnion (innerDarts RS keep)

/-- Internal incidences of one capped port face, with every actual dart
retained, rather than a count of possible boundary colours. -/
abbrev PortFaceInternal (port : BoundaryDart RS keep) :=
  {d : InternalDart RS keep // (retainedCappedFacePerm RS keep).SameCycle port.val d.val}

theorem transition_compl (face : OrbitFace RS) :
    orbitFaceSideTransitionDarts RS (fun v => ¬ keep v) face =
      orbitFaceSideTransitionDarts RS keep face := by
  ext d
  rw [mem_orbitFaceSideTransitionDarts_iff, mem_orbitFaceSideTransitionDarts_iff]
  constructor
  · rintro ⟨onFace, different⟩
    exact ⟨onFace, fun equal => different (congrArg Not equal)⟩
  · rintro ⟨onFace, different⟩
    refine ⟨onFace, fun equal => different (propext ?_)⟩
    exact not_iff_not.mp (Iff.of_eq equal)

theorem touched_compl : touchedFaces RS (fun v => ¬ keep v) = touchedFaces RS keep := by
  simp only [touchedFaces, transition_compl]

theorem inner_compl (face : OrbitFace RS) :
    innerDarts RS (fun v => ¬ keep v) face = innerDarts RS keep face := by
  simp only [innerDarts, transition_compl]

theorem available_compl :
    availableDarts RS (fun v => ¬ keep v) = availableDarts RS keep := by
  simp only [availableDarts, touched_compl]
  apply Finset.biUnion_congr rfl
  intro face _
  exact inner_compl RS keep face

theorem mem_innerDarts (face : OrbitFace RS) (d : RS.D) :
    d ∈ innerDarts RS keep face ↔ dartOrbitFace RS d = face ∧
      keep (RS.vertOf d) = keep (RS.vertOf (RS.alpha d)) := by
  simp only [innerDarts, Finset.mem_sdiff, mem_orbitFaceDarts_iff,
    mem_orbitFaceSideTransitionDarts_iff, RS.vert_phi_eq_vert_alpha]
  constructor
  · rintro ⟨onFace, noTransition⟩
    refine ⟨onFace, ?_⟩
    by_contra different
    exact noTransition ⟨onFace, different⟩
  · rintro ⟨onFace, equal⟩
    exact ⟨onFace, fun transition => transition.2 equal⟩

theorem innerDarts_card (face : OrbitFace RS) :
    (innerDarts RS keep face).card = (orbitFaceDarts RS face).card -
      (orbitFaceSideTransitionDarts RS keep face).card := by
  apply Finset.card_sdiff_of_subset
  exact Finset.filter_subset _ _

theorem port_original_face_touched
    (port : BoundaryDart RS keep) (d : RetainedDart RS keep)
    (same : (retainedCappedFacePerm RS keep).SameCycle port.val d) :
    dartOrbitFace RS d.val ∈ touchedFaces RS keep := by
  obtain ⟨b, original⟩ := touches_original_boundary RS keep port d same
  rw [touchedFaces, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, b.val.val, ?_⟩
  rw [mem_orbitFaceSideTransitionDarts_iff]
  refine ⟨Quotient.sound original.symm, ?_⟩
  intro equal
  apply b.property
  rw [← RS.vert_phi_eq_vert_alpha]
  exact equal.mp b.val.property

theorem port_internal_mem_available
    (port : BoundaryDart RS keep) (d : PortFaceInternal RS keep port) :
    d.val.val.val ∈ availableDarts RS keep := by
  apply Finset.mem_biUnion.mpr
  refine ⟨dartOrbitFace RS d.val.val.val,
    port_original_face_touched RS keep port d.val.val d.property, ?_⟩
  rw [mem_innerDarts]
  exact ⟨rfl, propext ⟨fun _ => d.val.property, fun _ => d.val.val.property⟩⟩

/-- The two actual port-face dart sets inject jointly into noncrossing
occurrences of original touched faces. Opposite based vertices make the
images disjoint; no independent marginal count is substituted. -/
theorem two_port_faces_bound
    (port : BoundaryDart RS keep) (opposite : BoundaryDart RS (fun v => ¬ keep v)) :
    Fintype.card (PortFaceInternal RS keep port) +
      Fintype.card (PortFaceInternal RS (fun v => ¬ keep v) opposite) ≤
        ∑ face ∈ touchedFaces RS keep, ((orbitFaceDarts RS face).card -
          (orbitFaceSideTransitionDarts RS keep face).card) := by
  let map : PortFaceInternal RS keep port ⊕
      PortFaceInternal RS (fun v => ¬ keep v) opposite →
      {d : RS.D // d ∈ availableDarts RS keep}
    | .inl d => ⟨d.val.val.val, port_internal_mem_available RS keep port d⟩
    | .inr d => ⟨d.val.val.val, by
        rw [← available_compl RS keep]
        exact port_internal_mem_available RS (fun v => ¬ keep v) opposite d⟩
  have injective : Function.Injective map := by
    intro x y equal
    have values := congrArg Subtype.val equal
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext (Subtype.ext (Subtype.ext values)))
      | inr y => exact False.elim (y.val.val.property (values ▸ x.val.val.property))
    | inr x =>
      cases y with
      | inl y => exact False.elim (x.val.val.property (values.symm ▸ y.val.val.property))
      | inr y => exact congrArg Sum.inr (Subtype.ext (Subtype.ext (Subtype.ext values)))
  calc
    _ = Fintype.card (PortFaceInternal RS keep port ⊕
        PortFaceInternal RS (fun v => ¬ keep v) opposite) := Fintype.card_sum.symm
    _ ≤ Fintype.card {d : RS.D // d ∈ availableDarts RS keep} :=
      Fintype.card_le_of_injective map injective
    _ = (availableDarts RS keep).card := Fintype.card_coe _
    _ ≤ ∑ face ∈ touchedFaces RS keep, (innerDarts RS keep face).card :=
      Finset.card_biUnion_le
    _ = _ := by simp only [innerDarts_card]

section GraphBacked

open _root_.SimpleGraph SimpleGraphDartRotation InducedShoreRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open GoertzelV24DeletedRegionRotationSplice

variable {W : Type} [Fintype W] [DecidableEq W]
    {G : _root_.SimpleGraph W} [DecidableRel G.Adj] (data : Data G)

local instance graphEdges : Fintype G.edgeSet := G.fintypeEdgeSet

/-- The literal retained facial length counts exactly the internal
incidences of its actual capped port face. The root-face observation is
retained explicitly; merely containing all port vertices would be weaker. -/
theorem port_face_card (side : Set W) (outer root : LiteralDart data side)
    (port : BoundaryDart data.toRotationSystem (· ∈ side))
    (onPortFace : (retainedCappedFacePerm data.toRotationSystem (· ∈ side)).SameCycle
      port.val (RetainedShoreFaceReturn.internalEquiv data side root).val) :
    ((literal data side outer).faceOrbit root).card =
      Fintype.card (PortFaceInternal data.toRotationSystem (· ∈ side) port) := by
  have marks (d : LiteralDart data side) :
      d ∈ (literal data side outer).faceOrbit root ↔
        (retainedCappedFacePerm data.toRotationSystem (· ∈ side)).SameCycle
          port.val (RetainedShoreFaceReturn.internalEquiv data side d).val := by
    rw [(literal data side outer).mem_faceOrbit,
      RetainedShoreFaceReturn.same_face_iff data side outer root d]
    exact ⟨fun h => onPortFace.trans h, fun h => onPortFace.symm.trans h⟩
  let e := (RetainedShoreFaceReturn.internalEquiv data side).subtypeEquiv
    (p := fun d => d ∈ (literal data side outer).faceOrbit root)
    (q := fun i => (retainedCappedFacePerm data.toRotationSystem (· ∈ side)).SameCycle port.val i.val)
    marks
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem touched_eq_cut_faces (cut : SmallCyclicEdgeCut G) :
    touchedFaces data.toRotationSystem cut.side = CyclicCutFaceBudget.faces data cut := by
  have kept : deletedRegionKeep (CyclicCutFaceBudget.deleted cut) =
      (fun v => ¬ cut.side v) := by
    funext v
    apply propext
    simp [deletedRegionKeep, CyclicCutFaceBudget.deleted]
  unfold CyclicCutFaceBudget.faces cutSideTransitionFaces
  rw [kept]
  exact (touched_compl data.toRotationSystem cut.side).symm

/-- The original connected spherical cut supplies the exact two-crossing
count needed by the joint incidence injection. Its literal port faces
are bounded by the already checked source-face excess. -/
theorem cut_port_dart_budget
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (cut : SmallCyclicEdgeCut G)
    (inside : (G.induce {v | cut.side v}).Connected)
    (outside : (G.induce {v | ¬ cut.side v}).Connected)
    (port : BoundaryDart data.toRotationSystem cut.side)
    (opposite : BoundaryDart data.toRotationSystem (fun v => ¬ cut.side v)) :
    Fintype.card (PortFaceInternal data.toRotationSystem cut.side port) +
      Fintype.card (PortFaceInternal data.toRotationSystem (fun v => ¬ cut.side v) opposite) ≤
        ∑ face ∈ CyclicCutFaceBudget.faces data cut,
          ((orbitFaceDarts data.toRotationSystem face).card - 2) := by
  have two := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    data.toRotationSystem sphere.spherical sphere.primalConnected
    sphere.vertexRotationCyclic sphere.edgeBridgeFree
  have kept : deletedRegionKeep (CyclicCutFaceBudget.deleted cut) =
      (fun v => ¬ cut.side v) := by
    funext v
    apply propext
    simp [deletedRegionKeep, CyclicCutFaceBudget.deleted]
  have comparison := two_port_faces_bound data.toRotationSystem cut.side port opposite
  rw [touched_eq_cut_faces data cut] at comparison
  refine comparison.trans_eq ?_
  apply Finset.sum_congr rfl
  intro face touched
  have count := CyclicCutFaceBudget.face_crossings data sphere two cut inside outside face touched
  rw [kept, transition_compl] at count
  rw [count]

end GraphBacked

end
end Mettapedia.GraphTheory.FourColor.CappedPortFaceIncidence
