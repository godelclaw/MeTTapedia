import MettapediaFourColor.SourceIndependentStar
import MettapediaFourColor.SourceFacePackingEquality

/-!
# A tightly packed source frontier has no branching vertices

Away from the independent selected vertices, every boundary incidence
points towards that set. Balance supplies equally many incoming and
outgoing incidences, while independence occupies at most half the source
star. Maximum degree six therefore permits at most one outgoing exit.
Tight packing gives the same uniqueness at the selected vertices.
-/
namespace FourColor.SourcePackedFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (faces : Finset (OrbitFace rotation.toRotationSystem)) (selected : Finset V)
  (independent : ∀ u ∈ selected, ∀ v ∈ selected, ¬ G.Adj u v)
  (cover : ∀ d ∈ SourceFaceFrontier.exits rotation faces,
    d.fst ∈ selected ∨ d.snd ∈ selected)

local notation "B" => SourceFaceFrontier.exits rotation faces

include sphere independent cover in
theorem off_selected (v : V) (away : v ∉ selected) :
    4 * (SourceBoundaryBalance.outgoing rotation faces v).card ≤ G.degree v := by
  let outgoing := SourceBoundaryBalance.outgoing rotation faces v
  let incoming := SourceBoundaryBalance.incoming rotation faces v
  let reverse := incoming.image SimpleGraph.Dart.symm
  have separate : Disjoint outgoing reverse := by
    apply Finset.disjoint_left.mpr
    intro d first second
    obtain ⟨e,member,same⟩ := Finset.mem_image.mp second
    have positive := (Finset.mem_filter.mp (Finset.mem_filter.mp first).1).2.1
    have negative := (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).2.2
    exact negative (same ▸ positive)
  have contained : outgoing ∪ reverse ⊆ SourceIndependentStar.towards (G := G) selected v := by
    intro d member
    rcases Finset.mem_union.mp member with first | second
    · obtain ⟨exit,source⟩ := Finset.mem_filter.mp first
      have target : d.snd ∈ selected := (cover d exit).resolve_left (source ▸ away)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,source,target⟩
    · change d ∈ incoming.image SimpleGraph.Dart.symm at second
      obtain ⟨e,entered,equal⟩ := Finset.mem_image.mp second
      obtain ⟨exit,target⟩ := Finset.mem_filter.mp entered
      rw [← equal]
      have source : e.fst ∈ selected := (cover e exit).resolve_right (target ▸ away)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,target,source⟩
  have count := Finset.card_le_card contained
  rw [Finset.card_union_of_disjoint separate] at count
  have reversed : reverse.card = incoming.card :=
    Finset.card_image_of_injective _ (fun _ _ same => by
      simpa only [SimpleGraph.Dart.symm_symm] using congrArg SimpleGraph.Dart.symm same)
  have balance := SourceBoundaryBalance.balance rotation faces v
  have half := SourceIndependentStar.bound rotation sphere selected independent v
  change outgoing.card = incoming.card at balance
  rw [reversed] at count
  change 4 * outgoing.card ≤ G.degree v
  omega

variable (low : ∀ v, 3 ≤ G.degree v) (upper : ∀ v, G.degree v ≤ 6)
  (inside : ∀ v ∈ selected,
    ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace rotation.toRotationSystem d ∈ faces)
  (outside : ∀ v ∈ selected,
    ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace rotation.toRotationSystem d ∉ faces)
  (tight : (SourceFaceFrontier.exits rotation faces).card = 2 * selected.card)

include sphere independent cover low upper inside outside tight in
theorem source_injective : Set.InjOn (fun d : G.Dart => d.fst) B := by
  intro d first e second same
  by_cases selectedSource : d.fst ∈ selected
  · exact SourceFacePackingEquality.source_unique rotation sphere low faces selected independent
      inside outside tight d e first second selectedSource same
  · have bound := off_selected rotation sphere faces selected independent cover d.fst selectedSource
    have maximum := upper d.fst
    have few : (SourceBoundaryBalance.outgoing rotation faces d.fst).card ≤ 1 := by omega
    exact (Finset.card_le_one.mp few) d (Finset.mem_filter.mpr ⟨first,rfl⟩)
      e (Finset.mem_filter.mpr ⟨second,same.symm⟩)

include sphere independent cover low upper inside outside tight in
theorem boundary_card : (SourceFaceFrontier.vertices rotation faces).card = (B).card := by
  exact Finset.card_image_iff.mpr
    (source_injective rotation sphere faces selected independent cover low upper
      inside outside tight)

include sphere independent cover low upper inside outside tight in
theorem target_injective : Set.InjOn (fun d : G.Dart => d.snd) B := by
  have source := source_injective rotation sphere faces selected independent cover low upper
    inside outside tight
  intro d first e second same
  have outgoing : (SourceBoundaryBalance.outgoing rotation faces d.snd).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨atA,sourceA⟩ := Finset.mem_filter.mp ha
    obtain ⟨atB,sourceB⟩ := Finset.mem_filter.mp hb
    exact source atA atB (sourceA.trans sourceB.symm)
  have incoming : (SourceBoundaryBalance.incoming rotation faces d.snd).card ≤ 1 := by
    rw [← SourceBoundaryBalance.balance]
    exact outgoing
  exact (Finset.card_le_one.mp incoming) d (Finset.mem_filter.mpr ⟨first,rfl⟩)
    e (Finset.mem_filter.mpr ⟨second,same.symm⟩)

end
end FourColor.SourcePackedFrontier
