import MettapediaFourColor.SourceJointEarAbsorption
import MettapediaFourColor.SourceLowOddColouring

/-!
# Joint absorption closes the two-ear original-source frontier

Remove all independent ears together, mapping them into the retained core.
Every old odd vertex not removed is an actual original pentagon. The
injective source labels therefore leave at least twelve minus the ear
count original pentagons outside the enlarged region. That region absorbs
at most the ear count pentagons, while its actual core degree is the ear
count plus six. The original region theorem supplies a complete source
colouring when there are two ears. No recursive colouring is assumed.
-/
namespace FourColor.SourceJointEarColouring
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (originalDegrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (R : RotationSystem.{0, 0, 0} V E) (core : V)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (q : X → V) (A : OriginalLowOddAncestry.Data G R core)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)

theorem core_kept : core ∉ (threes R core) := by simp [threes]

variable (F : NativeEarBatch.Form R (threes R core))

include F sphere originalDegrees degrees readback in
theorem ear_budget :
    (SourceCollapsedRegionAccount.pentagons (G := G)
      (SourceJointEarAbsorption.project R (threes R core) F core (core_kept R core) ∘ q)
      (SourceJointEarAbsorption.marker R (threes R core) F core (core_kept R core))).card +
      (NativeCoreParity.oddOutside R core).card ≤ 12 + (threes R core).card := by
  let P : V → F.Vertex :=
    SourceJointEarAbsorption.project R (threes R core) F core (core_kept R core)
  let c : F.Vertex := SourceJointEarAbsorption.marker R (threes R core) F core (core_kept R core)
  change (SourceCollapsedRegionAccount.pentagons (G := G) (P ∘ q) c).card +
    (NativeCoreParity.oddOutside R core).card ≤ 12 + (threes R core).card
  let old := NativeCoreParity.oddOutside R core
  let retained := old \ (threes R core)
  have subset : (threes R core) ⊆ old := by
    intro v member
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,away,by rw [three]; decide⟩
  have partition := Finset.card_sdiff_add_card_eq_card subset
  change retained.card + (threes R core).card = old.card at partition
  have cover : retained.image A.vertex ⊆
      SourceParityLocalization.exteriorFives (G := G) (P ∘ q) c := by
    intro x member
    obtain ⟨v,inside,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨oldMember,notEar⟩ := Finset.mem_sdiff.mp inside
    obtain ⟨away,odd⟩ := (Finset.mem_filter.mp oldMember).2
    have five : G.degree (A.vertex v) = 5 := by
      rcases A.odd v away odd with five | low
      · exact five
      · rcases degrees v away with three | five | six
        · exact (notEar (Finset.mem_filter.mpr ⟨Finset.mem_univ _,away,three⟩)).elim
        · omega
        · omega
    have outside : (P ∘ q) (A.vertex v) ≠ c := by
      rw [Function.comp_apply,readback v away]
      intro same
      rcases (SourceJointEarAbsorption.core_fibre R (threes R core) F core
          (core_kept R core) v).mp same with
          atCore | atEar
      · exact away atCore
      · exact notEar atEar
    simp only [SourceParityLocalization.exteriorFives,Finset.mem_filter,
      Finset.mem_univ,true_and]
    exact ⟨outside,five⟩
  have bound := Finset.card_le_card cover
  rw [Finset.card_image_of_injective _ A.injective] at bound
  have original := SourceParityLocalization.original_partition rotation sphere originalDegrees
    (P ∘ q) c
  change _ + old.card ≤ _
  omega

variable (geometry : Geometry R) (simple : NativeSimpleCore.Simple R)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)
  (large : 7 ≤ Nat.card {v // q v = core})

include F sphere originalDegrees degrees readback geometry simple onto observed single fibres
  large in
theorem colourable
    (near : ∀ v ∈ (threes R core), (rotationPrimalGraph R).Adj core v)
    (full : (NativeCoreParity.oddOutside R core).card = 12)
    (positive : 0 < (threes R core).card) (few : (threes R core).card ≤ 2)
    (coreDegree : degree R core = 2 * (threes R core).card + 6) : G.Colorable 4 := by
  let P : V → F.Vertex :=
    SourceJointEarAbsorption.project R (threes R core) F core (core_kept R core)
  let c : F.Vertex := SourceJointEarAbsorption.marker R (threes R core) F core (core_kept R core)
  have three : ∀ v ∈ (threes R core), degree R v = 3 := fun v member =>
    (Finset.mem_filter.mp member).2.2
  have simpleNew := SourceJointEarAbsorption.simple R (threes R core) F simple
  have ontoNew : Function.Surjective (P ∘ q) :=
    (SourceJointEarAbsorption.onto R (threes R core) F core (core_kept R core)).comp onto
  have graphNew : G.map (P ∘ q) = rotationPrimalGraph F.map :=
    SourceJointEarAbsorption.source_graph R (threes R core) F core (core_kept R core) geometry
      three near G q observed
  have singleNew : SourceConnectedFibres.SingleCore (P ∘ q) c :=
    SourceJointEarAbsorption.source_single R (threes R core) F core (core_kept R core) q single
  have fibresNew : SourceConnectedFibres.Connected G (P ∘ q) :=
    SourceJointEarAbsorption.source_fibres R (threes R core) F core (core_kept R core)
      near G q observed fibres
  have largeNew : 7 ≤ Nat.card {v // (P ∘ q) v = c} := by
    let embed : {v // q v = core} → {v // (P ∘ q) v = c} := fun v =>
      ⟨v.val,(congrArg P v.property).trans
        (SourceJointEarAbsorption.core_image R (threes R core) F core (core_kept R core))⟩
    have injective : Function.Injective embed := by
      intro a b same
      exact Subtype.ext (congrArg (fun v : {v // (P ∘ q) v = c} => v.val) same)
    exact large.trans (Nat.card_le_card_of_injective embed injective)
  have newCore := SourceJointEarAbsorption.core_degree R (threes R core) F core
    (core_kept R core) near coreDegree
  change degree F.map c = (threes R core).card + 6 at newCore
  have enough := SourceLowOddColouring.outside_card F.map c (P ∘ q)
    simpleNew ontoNew singleNew
  have oppositeNew : 7 ≤ Nat.card {v // (P ∘ q) v ≠ c} := by omega
  have budget := ear_budget rotation sphere originalDegrees R core degrees q A readback F
  change (SourceCollapsedRegionAccount.pentagons (G := G) (P ∘ q) c).card +
    (NativeCoreParity.oddOutside R core).card ≤ 12 + (threes R core).card at budget
  rcases SourceCollapsedRegionAccount.colourable_or_resource rotation sphere F.map c
      F.geometry simpleNew (P ∘ q) ontoNew graphNew singleNew originalDegrees fibresNew
      largeNew oppositeNew with solved | resource
  · exact solved
  · omega

omit F in
include sphere originalDegrees degrees readback geometry simple onto observed single fibres
  large in
theorem supplied_two_ear
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (full : (NativeCoreParity.oddOutside R core).card = 12)
    (two : (threes R core).card = 2) (ten : degree R core = 10) : G.Colorable 4 := by
  have three : ∀ v ∈ (threes R core), degree R v = 3 := fun v member =>
    (Finset.mem_filter.mp member).2.2
  have near : ∀ v ∈ (threes R core), (rotationPrimalGraph R).Adj core v := by
    intro v member
    obtain ⟨away,atThree⟩ := (Finset.mem_filter.mp member).2
    by_contra absent
    have lower := remote v away absent
    omega
  have independent : ∀ u ∈ (threes R core), ∀ v ∈ (threes R core),
      ¬ (rotationPrimalGraph R).Adj u v := by
    intro u first v second edge
    obtain ⟨away,atThree⟩ := (Finset.mem_filter.mp first).2
    obtain ⟨otherAway,otherThree⟩ := (Finset.mem_filter.mp second).2
    have six := isolated u away atThree v otherAway edge
    omega
  obtain ⟨F⟩ := NativeEarBatch.supplied R (threes R core) geometry three independent
  exact colourable rotation sphere originalDegrees R core degrees q A readback F geometry simple
    onto observed single fibres large near full (by omega) (by omega) (by omega)

end
end FourColor.SourceJointEarColouring
