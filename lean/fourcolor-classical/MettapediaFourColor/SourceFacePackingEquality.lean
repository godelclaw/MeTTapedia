import MettapediaFourColor.SourceFacePacking
import MettapediaFourColor.SourceBoundaryBalance

/-!
# Tight independent face packing has unique selected exits

At equality, outgoing exits based at the independent selected vertices
and incoming exits ending there each occupy exactly half the boundary.
Their source and target maps are injective. This records actual dart
uniqueness, rather than only coverage of unoriented boundary endpoints.
-/
namespace FourColor.SourceFacePackingEquality

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 3 ≤ G.degree v)
  (faces : Finset (OrbitFace rotation.toRotationSystem)) (selected : Finset V)
  (independent : ∀ u ∈ selected, ∀ v ∈ selected, ¬ G.Adj u v)
  (inside : ∀ v ∈ selected,
    ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace rotation.toRotationSystem d ∈ faces)
  (outside : ∀ v ∈ selected,
    ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace rotation.toRotationSystem d ∉ faces)
  (tight : (SourceFaceFrontier.exits rotation faces).card = 2 * selected.card)

local notation "B" => SourceFaceFrontier.exits rotation faces

include sphere low independent inside outside tight in
theorem endpoint_injective :
    Set.InjOn (fun d : G.Dart => d.fst) ((B).filter (fun d => d.fst ∈ selected)) ∧
    Set.InjOn (fun d : G.Dart => d.snd) ((B).filter (fun d => d.snd ∈ selected)) := by
  let left := (B).filter (fun d => d.fst ∈ selected)
  let right := (B).filter (fun d => d.snd ∈ selected)
  have covers (d : G.Dart) (member : d ∈ B) : d.fst ∈ selected ∨ d.snd ∈ selected := by
    have count := SourceFaceFrontier.exits_card rotation sphere low faces
    have exactCount : (crossingEdgeFinset (NativeTriangularDual.graph rotation sphere)
        (fun f => f ∈ faces)).card = 2 * selected.card := by omega
    exact (SourceFacePacking.bound_and_cover rotation sphere low faces selected independent
      inside outside).2 exactCount d member
  have leaves (v : V) (member : v ∈ selected) :
      ∃ d ∈ B, d.fst = v := by
    have mixed := SourceFaceFrontier.mixed_mem rotation sphere faces v
      (inside v member) (outside v member)
    exact Finset.mem_image.mp mixed
  have enters (v : V) (member : v ∈ selected) :
      ∃ d ∈ B, d.snd = v := by
    obtain ⟨d,exit,source⟩ := leaves v member
    have positive : 0 < (SourceBoundaryBalance.outgoing rotation faces v).card :=
      Finset.card_pos.mpr ⟨d,Finset.mem_filter.mpr ⟨exit,source⟩⟩
    have count := SourceBoundaryBalance.balance rotation faces v
    have incoming : (SourceBoundaryBalance.incoming rotation faces v).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨e,atVertex⟩ := incoming
    exact ⟨e,(Finset.mem_filter.mp atVertex).1,(Finset.mem_filter.mp atVertex).2⟩
  have leftImage : left.image (fun d : G.Dart => d.fst) = selected := by
    ext v
    constructor
    · intro member
      obtain ⟨d,exit,rfl⟩ := Finset.mem_image.mp member
      exact (Finset.mem_filter.mp exit).2
    · intro member
      obtain ⟨d,exit,source⟩ := leaves v member
      exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨exit,source ▸ member⟩,source⟩
  have rightImage : right.image (fun d : G.Dart => d.snd) = selected := by
    ext v
    constructor
    · intro member
      obtain ⟨d,exit,rfl⟩ := Finset.mem_image.mp member
      exact (Finset.mem_filter.mp exit).2
    · intro member
      obtain ⟨d,exit,target⟩ := enters v member
      exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨exit,target ▸ member⟩,target⟩
  have separate : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    intro d first second
    exact independent d.fst (Finset.mem_filter.mp first).2 d.snd
      (Finset.mem_filter.mp second).2 d.adj
  have partition : left ∪ right = B := by
    ext d
    simp only [left,right,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨member,_⟩ | ⟨member,_⟩) <;> exact member
    · intro member
      rcases covers d member with first | second
      · exact Or.inl ⟨member,first⟩
      · exact Or.inr ⟨member,second⟩
  have leftLower := Finset.card_image_le (s := left) (f := fun d : G.Dart => d.fst)
  have rightLower := Finset.card_image_le (s := right) (f := fun d : G.Dart => d.snd)
  rw [leftImage] at leftLower
  rw [rightImage] at rightLower
  have count := Finset.card_union_of_disjoint separate
  rw [partition] at count
  have leftExact : left.card = selected.card := by omega
  have rightExact : right.card = selected.card := by omega
  constructor
  · apply Finset.card_image_iff.mp
    rw [leftImage,leftExact]
  · apply Finset.card_image_iff.mp
    rw [rightImage,rightExact]

include sphere low independent inside outside tight in
theorem source_unique (d e : G.Dart) (first : d ∈ B) (second : e ∈ B)
    (selectedSource : d.fst ∈ selected) (same : d.fst = e.fst) : d = e := by
  have injective := (endpoint_injective rotation sphere low faces selected independent
    inside outside tight).1
  exact injective (Finset.mem_filter.mpr ⟨first,selectedSource⟩)
    (Finset.mem_filter.mpr ⟨second,same ▸ selectedSource⟩) same

end
end FourColor.SourceFacePackingEquality
