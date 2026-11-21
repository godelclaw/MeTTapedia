import MettapediaFourColor.CoreWheelFacialParity
import MettapediaFourColor.NativeThreeStarDegrees
import MettapediaFourColor.FlatDartTransport

/-!
# Original odd vertices retained by native core reductions

Outside vertices retain distinct original labels and their original parity.
If all twelve original degree-five vertices are still observed outside the
core, every unobserved original vertex has degree six. The actual normalized
wheel supplies these labels; legal four-folds and degree-two deletions
preserve them. Caps and degree-three moves require separate accounting.
-/
namespace FourColor.OriginalOddAncestry
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {W V E : Type} [Fintype W] [DecidableEq W]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : SimpleGraph W) [G.LocallyFinite]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)

structure Data where
  vertex : V → W
  injective : Function.Injective vertex
  parity : ∀ v, v ≠ core → (Odd (degree R v) ↔ G.degree (vertex v) = 5)

def fives : Finset W := Finset.univ.filter fun w => G.degree w = 5

namespace Data
variable {G R core} (A : Data G R core)

/-- Original vertices not represented by a retained outside vertex. -/
def unseen : Finset W := Finset.univ.filter fun w =>
  ∀ v, v ≠ core → A.vertex v ≠ w

theorem odd_image_subset : (NativeCoreParity.oddOutside R core).image A.vertex ⊆ fives G := by
  intro w member
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp member
  obtain ⟨away, odd⟩ := (Finset.mem_filter.mp hv).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (A.parity v away).mp odd⟩

theorem saturated_image (count : (fives G).card = 12)
    (full : (NativeCoreParity.oddOutside R core).card = 12) :
    (NativeCoreParity.oddOutside R core).image A.vertex = fives G := by
  apply Finset.eq_of_subset_of_card_le A.odd_image_subset
  rw [Finset.card_image_of_injective _ A.injective, count, full]

theorem saturated_flat (degrees : ∀ w, G.degree w = 5 ∨ G.degree w = 6)
    (count : (fives G).card = 12)
    (full : (NativeCoreParity.oddOutside R core).card = 12) :
    ∀ w ∈ A.unseen, G.degree w = 6 := by
  intro w absent
  rcases degrees w with five | six
  · have member : w ∈ fives G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, five⟩
    rw [← A.saturated_image count full] at member
    obtain ⟨v, odd, same⟩ := Finset.mem_image.mp member
    exact ((Finset.mem_filter.mp absent).2 v (Finset.mem_filter.mp odd).2.1 same).elim
  · exact six

section Four
open EulerianFourStar
variable (d : R.D) (geometry : Geometry R) (four : degree R (R.vertOf d) = 4)
  (minimum : ∀ v, 3 ≤ degree R v) (legal : LegalPair R d)

local notation "S" => reduced R d geometry four minimum legal
local notation "q" => vertexLabel R d legal
local notation "c" => neighbour R d 0

def fourStep (A : Data G R c) : Data G S (q c) where
  vertex v := A.vertex v.val
  injective := A.injective.comp Subtype.val_injective
  parity v away := (NativeCoreParity.four_parity R d geometry four minimum legal v away).trans
    (A.parity v.val (NativeCoreFourUpper.original_away R d legal v away))

theorem four_unseen_mono (A : Data G R c) :
    A.unseen ⊆ (A.fourStep d geometry four minimum legal).unseen := by
  intro w absent
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro v away
  exact (Finset.mem_filter.mp absent).2 v.val
    (NativeCoreFourUpper.original_away R d legal v away)

omit [Fintype W] [DecidableEq W] in
theorem four_original_budget (A : Data G R c) :
    (NativeCoreParity.oddOutside S (q c)).card +
      (if G.degree (A.vertex (neighbour R d 2)) = 5 then 1 else 0) =
        (NativeCoreParity.oddOutside R c).card := by
  have parity := A.parity (neighbour R d 2) legal.distinct.symm
  simpa only [parity] using NativeCoreParity.four_budget_exact R d geometry four minimum legal

end Four

section Two
open EulerianTwoStar
variable (d : R.D) (geometry : Geometry R) (two : degree R (R.vertOf d) = 2)
  (nonbase : 3 < Fintype.card V)

local notation "S" => EulerianTwoStar.reduced R d geometry two nonbase
local notation "c" => R.vertOf (R.alpha d)
local notation "C" => projectVertex R d geometry two nonbase c

def twoStep (A : Data G R c) : Data G S C where
  vertex v := A.vertex v.val
  injective := A.injective.comp Subtype.val_injective
  parity v away := (NativeCoreParity.two_parity R d geometry two nonbase v).trans
    (A.parity v.val (NativeCoreTwoUpper.original_away R d geometry two nonbase v away))

theorem two_unseen_mono (A : Data G R c) :
    A.unseen ⊆ (A.twoStep d geometry two nonbase).unseen := by
  intro w absent
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro v away
  exact (Finset.mem_filter.mp absent).2 v.val
    (NativeCoreTwoUpper.original_away R d geometry two nonbase v away)

end Two

section Three
open NativeThreeStar
variable (d : R.D) (geometry : Geometry R) (three : degree R (R.vertOf d) = 3)
  (i : Fin 3) (notZero : i ≠ 0)

local notation "S" => NativeThreeStar.reduced R d geometry three
local notation "c" => neighbour R d 0
local notation "b" => neighbour R d i
local notation "C" => project R d geometry three c
local notation "B" => project R d geometry three b

omit [Fintype W] [DecidableEq W] in
include notZero in
/-- Keeping the original labels across an isolated three-star deletion
    cannot preserve original parity. A new ancestry argument is required. -/
theorem no_three_preservation (A : Data G R c) (six : degree R b = 6)
    (next : Data G S C) (retained : ∀ v, next.vertex v = A.vertex v.val) : False := by
  have different : b ≠ c := (neighbour_injective R d geometry three).ne notZero
  have oldNot : G.degree (A.vertex b) ≠ 5 := by
    intro five
    have odd := (A.parity b different).mpr five
    rw [six] at odd
    exact (by decide : ¬ Odd 6) odd
  have notCore : B ≠ C := by
    intro same
    have value := congrArg Subtype.val same
    rw [project_value R d geometry three _ (neighbour_away R d i),
      project_value R d geometry three _ (neighbour_away R d 0)] at value
    exact different value
  have balance := neighbour_degree R d geometry three i
  have five : degree S B = 5 := by omega
  have oldFive := (next.parity B notCore).mp (by rw [five]; decide)
  rw [retained,project_value R d geometry three _ (neighbour_away R d i)] at oldFive
  exact oldNot oldFive

end Three
end Data

end
end FourColor.OriginalOddAncestry

namespace FourColor.OriginalWheelOddAncestry
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness ReferenceRotationRealization
open CoreWheelFacialParity

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : SimpleGraphDartRotation.Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : EvenWheelBoundaryReading.Index n,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even (n + 5))
  (F : CoreWheelFacialNormalization.Form rotation geometry d degree profile even)

local notation "P" => CoreWheelEntry.occurrence rotation geometry d degree profile even
local notation "q" => CoreWheelRemote.quotient P
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
local instance : Fintype (CoreWheelRemote.Vertex P) := Fintype.ofFinite _
local instance : DecidableEq (CoreWheelRemote.Vertex P) := Classical.decEq _

variable (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (outer : F.Dart) (core : Orbit F.map.node)

local notation "R" => NativeTriangularRealization.rotation F.toForm outer
local notation "L" => NativeWheelCurvature.labels rotation geometry d degree profile even
  F.toForm sphere
local notation "original" => originalVertex rotation geometry d degree profile even F

def data (atCore : L core = q (P).hub) : OriginalOddAncestry.Data G R core where
  vertex := original
  injective := original_injective rotation geometry d degree profile even F sphere
  parity v away := by
    let point := (Quotient.exists_rep v).choose
    have representative : (R).vertOf point = v := (Quotient.exists_rep v).choose_spec
    have outside : q (original v) ≠ q (P).hub := by
      intro same
      apply away
      apply (L).injective
      rw [original_label, same]
      exact atCore.symm
    have parity := degree_parity rotation geometry d degree profile even F
      sphere outer point (original v) outside rfl
    rw [representative] at parity
    refine parity.trans ?_
    rcases degrees (original v) with five | six
    · rw [five]
      decide +kernel
    · rw [six]
      decide +kernel

theorem unseen_iff_cluster (atCore : L core = q (P).hub) (v : V) :
    v ∈ (data rotation geometry d degree profile even F sphere degrees outer core atCore).unseen ↔
      v ∈ (P).cluster := by
  let A := data rotation geometry d degree profile even F sphere degrees outer core atCore
  constructor
  · intro absent
    by_contra outside
    have different : q v ≠ q (P).hub := by
      intro same
      exact outside ((JointWheelQuotient.quotient_eq_hub_iff
        (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () v).mp same)
    let w := (L).symm (q v)
    have at_w : L w = q v := (L).apply_symm_apply (q v)
    have away : w ≠ core := by
      intro same
      apply different
      rw [← at_w, same]
      exact atCore
    have same : original w = v := by
      have labels : q (original w) = q v :=
        (original_label rotation geometry d degree profile even F sphere w).symm.trans at_w
      rcases CoreWheelRemote.single_core P _ _ labels with equal | hit
      · exact equal
      · exact (different (labels.symm.trans hit)).elim
    exact (Finset.mem_filter.mp absent).2 w away same
  · intro inside
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro w away same
    apply away
    apply (L).injective
    have actual : original w = v := same
    rw [original_label, actual]
    exact ((JointWheelQuotient.quotient_eq_hub_iff
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () v).mpr inside).trans atCore.symm

include sphere degrees in
theorem source_fives : (OriginalOddAncestry.fives G).card = 12 := by
  have sets : OriginalOddAncestry.fives G = SixStarCounting.defects G := by
    ext v
    rcases degrees v with five | six
    · simp [OriginalOddAncestry.fives, SixStarCounting.defects, five]
    · simp [OriginalOddAncestry.fives, SixStarCounting.defects, six]
  rw [sets]
  exact SphericalSixStarSupply.defects_twelve G rotation sphere degrees

include degrees in
theorem saturated_cluster_flat (atCore : L core = q (P).hub)
    (full : (NativeCoreParity.oddOutside R core).card = 12) :
    ∀ v ∈ (P).cluster, G.degree v = 6 := by
  let A := data rotation geometry d degree profile even F sphere degrees outer core atCore
  have flat := A.saturated_flat degrees (source_fives rotation sphere degrees) full
  intro v inside
  exact flat v ((unseen_iff_cluster rotation geometry d degree profile even F sphere degrees
    outer core atCore v).mpr inside)

include degrees in
theorem saturated_source_commute (atCore : L core = q (P).hub)
    (full : (NativeCoreParity.oddOutside R core).card = 12)
    (point : G.Dart) (inside : point.snd ∈ (P).cluster) :
    FlatDartTransport.along rotation.toRotationSystem
        (FlatDartTransport.across rotation.toRotationSystem point) =
      FlatDartTransport.across rotation.toRotationSystem
        (FlatDartTransport.along rotation.toRotationSystem point) := by
  apply FlatDartTransport.commute_at rotation.toRotationSystem
    (EulerianSphere.ofSimple rotation sphere)
  change EulerianSphere.degree rotation.toRotationSystem point.snd = 6
  rw [EulerianSimpleColouring.degree]
  exact saturated_cluster_flat rotation geometry d degree profile even F sphere degrees outer core
    atCore full point.snd inside

end
end FourColor.OriginalWheelOddAncestry
