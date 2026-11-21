import MettapediaFourColor.SourceFaceFrontier

/-!
# Independent mixed vertices occupy two distinct boundary edges each

At an original vertex incident to both selected and unselected faces, the
cyclic rotation supplies an outgoing exit and an incoming exit. If the
vertices are independent, all these actual oriented boundary edges are
distinct. The bound concerns the joint original cut, without assuming that
it is a simple contour or choosing separate boundary colourings.
-/
namespace FourColor.SourceFacePacking

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (low : ∀ v, 3 ≤ G.degree v)

local notation "R" => rotation.toRotationSystem
local notation "H" => NativeTriangularDual.graph rotation sphere
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere low in
theorem bound_and_cover (faces : Finset (OrbitFace R)) (selected : Finset V)
    (independent : ∀ u ∈ selected, ∀ v ∈ selected, ¬ G.Adj u v)
    (inside : ∀ v ∈ selected,
      ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace R d ∈ faces)
    (outside : ∀ v ∈ selected,
      ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace R d ∉ faces) :
    2 * selected.card ≤ (crossingEdgeFinset H (fun f => f ∈ faces)).card ∧
      ((crossingEdgeFinset H (fun f => f ∈ faces)).card = 2 * selected.card →
        ∀ d ∈ SourceFaceFrontier.exits rotation faces,
          d.fst ∈ selected ∨ d.snd ∈ selected) := by
  let boundary := SourceFaceFrontier.exits rotation faces
  have outgoing (v : ↥selected) : ∃ d : ↥boundary, d.val.fst = v.val := by
    have member := SourceFaceFrontier.mixed_mem rotation sphere faces v.val
      (inside v.val v.property) (outside v.val v.property)
    obtain ⟨d,exit,atVertex⟩ := Finset.mem_image.mp member
    exact ⟨⟨d,exit⟩,atVertex⟩
  have incoming (v : ↥selected) : ∃ d : ↥boundary, d.val.snd = v.val := by
    let other := Finset.univ \ faces
    have fromOutside : ∃ d : G.Dart, d.fst = v.val ∧ dartOrbitFace R d ∈ other := by
      obtain ⟨d,atVertex,member⟩ := outside v.val v.property
      exact ⟨d,atVertex,by simp [other,member]⟩
    have fromInside : ∃ d : G.Dart, d.fst = v.val ∧ dartOrbitFace R d ∉ other := by
      obtain ⟨d,atVertex,member⟩ := inside v.val v.property
      exact ⟨d,atVertex,by simp [other,member]⟩
    have member := SourceFaceFrontier.mixed_mem rotation sphere other v.val
      fromOutside fromInside
    obtain ⟨d,exit,atVertex⟩ := Finset.mem_image.mp member
    obtain ⟨first,last⟩ := (Finset.mem_filter.mp exit).2
    have reverse : d.symm ∈ boundary := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,?_⟩
      · simpa [other] using last
      · simpa [other] using first
    exact ⟨⟨d.symm,reverse⟩,atVertex⟩
  choose leave leaveAt using outgoing
  choose enter enterAt using incoming
  let encode : ↥selected ⊕ ↥selected → ↥boundary := Sum.elim leave enter
  have disjoint (u v : ↥selected) : leave u ≠ enter v := by
    intro same
    have ends := (leave u).val.adj
    have left := leaveAt u
    have right : (leave u).val.snd = v.val := same ▸ enterAt v
    rw [left,right] at ends
    exact independent u.val u.property v.val v.property ends
  have injective : Function.Injective encode := by
    intro a b same
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have ends := congrArg (fun d : ↥boundary => d.val.fst) same
        exact congrArg Sum.inl (Subtype.ext ((leaveAt a).symm.trans (ends.trans (leaveAt b))))
      | inr b => exact (disjoint a b same).elim
    | inr a =>
      cases b with
      | inl b => exact (disjoint b a same.symm).elim
      | inr b =>
        have ends := congrArg (fun d : ↥boundary => d.val.snd) same
        exact congrArg Sum.inr (Subtype.ext ((enterAt a).symm.trans (ends.trans (enterAt b))))
  have count := Nat.card_le_card_of_injective encode injective
  have selectedCard : Nat.card ↥selected = selected.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have boundaryCard : Nat.card ↥boundary = boundary.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have boundaryEq : boundary.card =
      (crossingEdgeFinset H (fun f => f ∈ faces)).card :=
    SourceFaceFrontier.exits_card rotation sphere low faces
  rw [Nat.card_sum,selectedCard,boundaryCard] at count
  have bound : 2 * selected.card ≤ boundary.card := by omega
  refine ⟨bound.trans_eq boundaryEq,?_⟩
  intro tight d member
  have exactCard : selected.card + selected.card = boundary.card := by omega
  have cards : Fintype.card (↥selected ⊕ ↥selected) = Fintype.card ↥boundary := by
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
    exact exactCard
  have onto := (Fintype.bijective_iff_injective_and_card encode).mpr ⟨injective,cards⟩
    |>.surjective
  obtain ⟨a,same⟩ := onto ⟨d,member⟩
  cases a with
  | inl a =>
    have ends := congrArg (fun e : ↥boundary => e.val.fst) same
    exact Or.inl (((leaveAt a).symm.trans ends) ▸ a.property)
  | inr a =>
    have ends := congrArg (fun e : ↥boundary => e.val.snd) same
    exact Or.inr (((enterAt a).symm.trans ends) ▸ a.property)

include sphere low in
theorem independent_bound (faces : Finset (OrbitFace R)) (selected : Finset V)
    (independent : ∀ u ∈ selected, ∀ v ∈ selected, ¬ G.Adj u v)
    (inside : ∀ v ∈ selected,
      ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace R d ∈ faces)
    (outside : ∀ v ∈ selected,
      ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace R d ∉ faces) :
    2 * selected.card ≤ (crossingEdgeFinset H (fun f => f ∈ faces)).card :=
  (bound_and_cover rotation sphere low faces selected independent inside outside).1

end
end FourColor.SourceFacePacking
