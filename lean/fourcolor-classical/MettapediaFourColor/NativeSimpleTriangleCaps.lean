import MettapediaFourColor.NativeSimpleAdaptiveCap
import MettapediaFourColor.NativeTriangleContinuation

/-!
# Both actual triangle caps retain the stronger native induction invariant

The source cut constructs the two caps, supplies their shared odd resource
and fixes the marked source vertex in each. Adaptive cleanup preserves
off-core edge uniqueness and strict original dart descent on both shores.
No colourable boundary or successful choice is an input.
-/
namespace FourColor.NativeSimpleTriangleCaps

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere EulerianFourStar NativeSimpleCore

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (chord : R.D)
  (chordSource : R.vertOf chord = neighbour R d 0)
  (chordTarget : R.vertOf (R.alpha chord) = neighbour R d 2)
  (side : OrbitFace R → Prop) (separates : NativeBlockedTriangleSplit.Cut R d chord side)

local notation "S" => NativeTriangleSideGeometry.raw R d chord side separates
local notation "outer" => NativeTriangleSideGeometry.outer R d chord side separates
local notation "other" => NativeTriangleJointBudget.opposite R side
local notation "reverse" => NativeTriangleJointBudget.reverse R d chord side separates
local notation "T" => NativeTriangleSideGeometry.raw R d chord other reverse
local notation "otherOuter" => NativeTriangleSideGeometry.outer R d chord other reverse

include geometry four chordSource chordTarget in
theorem normalized
    (upper : ∀ v, v ≠ neighbour R d 0 → degree R v ≤ 6)
    (remote : ∀ v, v ≠ neighbour R d 0 →
      ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v)
    (simple : Away R (neighbour R d 0)) (i : Fin 3) (notZero : i ≠ 0)
    (budget : (NativeTriangleAdaptiveBudget.interiorOdd (S) outer i).card + 1 ≤ 12) :
    (rotationPrimalGraph (S)).Colorable 4 ∨
      ∃ F : NativeTwoNormalization.Form (S), Away F.map F.core ∧
        Nat.card F.map.D < Nat.card R.D := by
  have faithful := NativeSimpleMoves.face_side R (neighbour R d 0) side outer
    (NativeThreeStar.neighbour (S) outer 0) rfl simple
  rcases NativeSimpleAdaptiveCap.normalized (S) outer
      (NativeTriangleSideGeometry.spherical R d geometry four chord chordSource chordTarget
        side separates)
      (NativeTriangleHubDegree.hub_three R d geometry four chord chordSource chordTarget
        side separates) i notZero
      (NativeTriangleCapFrame.upper R d chord side separates upper)
      (NativeTriangleCapFrame.remote_minimum R d geometry chord chordSource chordTarget
        side separates remote) budget faithful with solved | pending
  · exact Or.inl solved
  · obtain ⟨F,away⟩ := pending
    have smaller : Nat.card F.map.D ≤ Nat.card (S).D := by
      simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le (S) F
    exact Or.inr ⟨F,away,smaller.trans_lt
      (NativeTriangleSideGeometry.strict_darts R d geometry four chord chordSource chordTarget
        side separates)⟩

include geometry four chordSource chordTarget in
theorem paired
    (upper : ∀ v, v ≠ neighbour R d 0 → degree R v ≤ 6)
    (remote : ∀ v, v ≠ neighbour R d 0 →
      ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (neighbour R d 0)).card ≤ 12)
    (simple : Away R (neighbour R d 0)) :
    ((rotationPrimalGraph (S)).Colorable 4 ∨
      ∃ F : NativeTwoNormalization.Form (S), Away F.map F.core ∧ Nat.card F.map.D < Nat.card R.D) ∧
    ((rotationPrimalGraph (T)).Colorable 4 ∨
      ∃ F : NativeTwoNormalization.Form (T),
        Away F.map F.core ∧ Nat.card F.map.D < Nat.card R.D) := by
  obtain ⟨i,nonzero,label⟩ := NativeTriangleCapFrame.orientation R d geometry four chord
    chordSource chordTarget side separates
  obtain ⟨j,otherNonzero,otherLabel⟩ := NativeTriangleCapFrame.orientation R d geometry four chord
    chordSource chordTarget other reverse
  have joint : (NativeTriangleAdaptiveBudget.interiorOdd (S) outer i).card +
      (NativeTriangleAdaptiveBudget.interiorOdd (T) otherOuter j).card ≤ 12 := by
    rw [NativeTriangleJointBudget.interior_eq R d chord side separates i label,
      NativeTriangleJointBudget.interior_eq R d chord other reverse j otherLabel]
    exact (NativeTriangleJointBudget.joint R d geometry chord chordSource chordTarget
      side separates).trans odd
  obtain ⟨left,right⟩ := NativeTriangleAdaptiveBudget.paired_budgets (S) outer
    (NativeTriangleSideGeometry.spherical R d geometry four chord chordSource chordTarget
      side separates)
    (NativeTriangleHubDegree.hub_three R d geometry four chord chordSource chordTarget
      side separates) i nonzero (T) otherOuter
    (NativeTriangleSideGeometry.spherical R d geometry four chord chordSource chordTarget
      other reverse)
    (NativeTriangleHubDegree.hub_three R d geometry four chord chordSource chordTarget
      other reverse) j otherNonzero joint
  exact ⟨normalized R d geometry four chord chordSource chordTarget side separates
    upper remote simple i nonzero left,
    normalized R d geometry four chord chordSource chordTarget other reverse
      upper remote simple j otherNonzero right⟩

end
end FourColor.NativeSimpleTriangleCaps
