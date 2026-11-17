import MettapediaFourColor.NativeTriangleJointBudget
import MettapediaFourColor.NativeTwoSeamContinuation
import MettapediaFourColor.CliqueShoreColouring

/-!
# A blocked distinct core pair is a closed case of native strict induction

Source geometry constructs both actual triangle caps and supplies their
joint parity resource. Adaptive cap cleanup returns the same induction
domain. Strictly smaller complete colourings reconstruct through one
palette alignment on the whole shared triangle. No degree-sum guard on
the other opposite pair is needed.
-/
namespace FourColor.NativeTriangleContinuation

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere EulerianFourStar NativeFaceSideRotation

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

local notation "other" => NativeTriangleJointBudget.opposite R side
local notation "reverse" => NativeTriangleJointBudget.reverse R d chord side separates
local notation "S" => NativeTriangleSideGeometry.raw R d chord side separates
local notation "T" => NativeTriangleSideGeometry.raw R d chord other reverse
local notation "outer" => NativeTriangleSideGeometry.outer R d chord side separates
local notation "otherOuter" => NativeTriangleSideGeometry.outer R d chord other reverse

variable (oldUpper : ∀ v, v ≠ neighbour R d 0 → degree R v ≤ 6)
  (oldRemote : ∀ v, v ≠ neighbour R d 0 →
    ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v)
  (oldOdd : (NativeCoreParity.oddOutside R (neighbour R d 0)).card ≤ 12)

include geometry four chordSource chordTarget oldUpper oldRemote oldOdd in
theorem normalized_pair :
    ((rotationPrimalGraph (S)).Colorable 4 ∨ Nonempty (NativeTwoNormalization.Form (S))) ∧
      ((rotationPrimalGraph (T)).Colorable 4 ∨ Nonempty (NativeTwoNormalization.Form (T))) := by
  obtain ⟨i,nonzero,label⟩ := NativeTriangleCapFrame.orientation R d geometry four chord
    chordSource chordTarget side separates
  obtain ⟨j,otherNonzero,otherLabel⟩ := NativeTriangleCapFrame.orientation R d geometry four chord
    chordSource chordTarget other reverse
  have joint : (NativeTriangleAdaptiveBudget.interiorOdd (S) outer i).card +
      (NativeTriangleAdaptiveBudget.interiorOdd (T) otherOuter j).card ≤ 12 := by
    rw [NativeTriangleJointBudget.interior_eq R d chord side separates i label,
      NativeTriangleJointBudget.interior_eq R d chord other reverse j otherLabel]
    exact (NativeTriangleJointBudget.joint R d geometry chord chordSource chordTarget
      side separates).trans oldOdd
  exact NativeTriangleAdaptiveBudget.normalized_pair (S) outer
    (NativeTriangleSideGeometry.spherical R d geometry four chord chordSource chordTarget
      side separates)
    (NativeTriangleHubDegree.hub_three R d geometry four chord chordSource chordTarget
      side separates) i nonzero (T) otherOuter
    (NativeTriangleSideGeometry.spherical R d geometry four chord chordSource chordTarget
      other reverse)
    (NativeTriangleHubDegree.hub_three R d geometry four chord chordSource chordTarget
      other reverse)
    j otherNonzero
    (NativeTriangleCapFrame.upper R d chord side separates oldUpper)
    (NativeTriangleCapFrame.remote_minimum R d geometry chord chordSource chordTarget
      side separates oldRemote)
    (NativeTriangleCapFrame.upper R d chord other reverse oldUpper)
    (NativeTriangleCapFrame.remote_minimum R d geometry chord chordSource chordTarget
      other reverse oldRemote) joint

include geometry four chordSource chordTarget in
theorem cap_colour (smaller : NativeTwoSeamContinuation.Smaller R)
    (normalized : (rotationPrimalGraph (S)).Colorable 4 ∨
      Nonempty (NativeTwoNormalization.Form (S))) : (rotationPrimalGraph (S)).Colorable 4 := by
  rcases normalized with solved | pending
  · exact solved
  · obtain ⟨next⟩ := pending
    have size : Nat.card next.map.D ≤ Nat.card (S).D := by
      simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le (S) next
    have strict : Nat.card next.map.D < Nat.card R.D := size.trans_lt
      (NativeTriangleSideGeometry.strict_darts R d geometry four chord chordSource chordTarget
        side separates)
    have reduced := smaller next.map next.core next.geometry next.minimum next.upper next.remote
      next.odd next.low strict
    obtain ⟨full,_⟩ := next.reconstruct reduced.some
    exact ⟨full⟩

include geometry four chordSource chordTarget in
theorem reconstruct {C : Type*}
    (a : (rotationPrimalGraph (S)).Coloring C)
    (b : (rotationPrimalGraph (T)).Coloring C) :
    ∃ p : Equiv.Perm C, ∃ full : (rotationPrimalGraph R).Coloring C,
      (∀ v : Vertex R side, full v.val = a v) ∧
      (∀ v : Vertex R other, full v.val = p (b v)) := by
  let leftIso := NativeTriangleSideGeometry.graphIso R d geometry chord chordSource chordTarget
    side separates
  let rightIso := NativeTriangleSideGeometry.graphIso R d geometry chord chordSource chordTarget
    other reverse
  exact CliqueShoreColouring.reconstruct (rotationPrimalGraph R)
    (rotationPrimalGraph (S)) (rotationPrimalGraph (T)) _ _ _
    (NativeTriangleSideGeometry.shore_split R d geometry four chord chordSource chordTarget
      side separates)
    (NativeTriangleJointBudget.opposite_shore R d side) leftIso rightIso a b

include geometry four chordSource chordTarget oldUpper oldRemote oldOdd in
theorem colourable_of_smaller (smaller : NativeTwoSeamContinuation.Smaller R) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨side,separates,_⟩ := NativeBlockedTriangleSplit.supplied R d geometry four chord
    chordSource chordTarget
  obtain ⟨left,right⟩ := normalized_pair R d geometry four chord chordSource chordTarget
    side separates oldUpper oldRemote oldOdd
  let opposite := NativeTriangleJointBudget.opposite R side
  have oppositeCut := NativeTriangleJointBudget.reverse R d chord side separates
  have lc := cap_colour R d geometry four chord chordSource chordTarget side separates smaller left
  have rc := cap_colour R d geometry four chord chordSource chordTarget
    opposite oppositeCut smaller right
  obtain ⟨_,full,_,_⟩ := reconstruct R d geometry four chord chordSource chordTarget side separates
    lc.some rc.some
  exact ⟨full⟩

end
end FourColor.NativeTriangleContinuation
