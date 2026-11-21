import MettapediaFourColor.SourceExceptionalOddCount

/-!
# Ordinary native reductions do not create original odd defects

The exceptional observations are actual noncore odd vertices whose complete
original labels have degree different from five. A four-fold and a two-star
deletion inject their surviving exceptional observations into the old set.
Thus any previously supplied bound persists through these operations.
-/
namespace FourColor.OriginalOddDefectBudget

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {X V E : Type} [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : SimpleGraph X) [DecidableRel G.Adj]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)
  (A : OriginalLowOddAncestry.Data G R core)

def exceptional : Finset V := Finset.univ.filter (fun v =>
  v ≠ core ∧ Odd (degree R v) ∧ G.degree (A.vertex v) ≠ 5)

omit [DecidableEq X] in
theorem exact_empty (B : OriginalOddAncestry.Data G R core) :
    exceptional G R core (OriginalLowOddAncestry.of_exact G R core B) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v member
  obtain ⟨away,odd,notFive⟩ := (Finset.mem_filter.mp member).2
  exact notFive ((B.parity v away).mp odd)

variable (rotation : SimpleGraphDartRotation.Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6)
  (q : X → V) (readback : ∀ v, v ≠ core → q (A.vertex v) = v)

include sphere degrees readback in
theorem source_count : (SourceCollapsedRegionAccount.pentagons (G := G) q core).card +
    (NativeCoreParity.oddOutside R core).card ≤ 12 + (exceptional G R core A).card := by
  apply SourceExceptionalOddCount.count rotation sphere degrees R core q A.vertex A.injective
    readback (exceptional G R core A)
  intro v away odd
  by_cases five : G.degree (A.vertex v) = 5
  · exact Or.inl five
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,away,odd,five⟩)

section Four
open EulerianFourStar
variable (d : R.D) (geometry : Geometry R) (four : degree R (R.vertOf d) = 4)
  (minimum : ∀ v, 3 ≤ degree R v) (legal : LegalPair R d)
local instance : Fintype (FoldVertex R d) :=
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype _
local instance : Fintype (EulerianDartDeletion.Edge R (keep R d)) :=
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype _

omit [DecidableEq X] in
include geometry four minimum legal in
theorem four_le (B : OriginalLowOddAncestry.Data G R (neighbour R d 0)) :
    (exceptional G (reduced R d geometry four minimum legal) (vertexLabel R d legal
      (neighbour R d 0)) (B.fourStep d geometry four minimum legal)).card ≤
      (exceptional G R (neighbour R d 0) B).card := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro v member
    obtain ⟨away,odd,notFive⟩ := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      NativeCoreFourUpper.original_away R d legal v away,
      (NativeCoreParity.four_parity R d geometry four minimum legal v away).mp odd,notFive⟩
  · intro a _ b _ same
    exact Subtype.ext same
end Four

section Two
open EulerianTwoStar
variable (d : R.D) (geometry : Geometry R) (two : degree R (R.vertOf d) = 2)
  (nonbase : 3 < Fintype.card V)
local instance : Fintype (EulerianDartDeletion.Vertex R (keep R d)) :=
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype _
local instance : Fintype (EulerianDartDeletion.Edge R (keep R d)) :=
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype _

omit [DecidableEq X] in
include geometry two nonbase in
theorem two_le (B : OriginalLowOddAncestry.Data G R (R.vertOf (R.alpha d))) :
    (exceptional G (reduced R d geometry two nonbase)
      (projectVertex R d geometry two nonbase (R.vertOf (R.alpha d)))
      (B.twoStep d geometry two nonbase)).card ≤
      (exceptional G R (R.vertOf (R.alpha d)) B).card := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro v member
    obtain ⟨away,odd,notFive⟩ := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      NativeCoreTwoUpper.original_away R d geometry two nonbase v away,
      (NativeCoreParity.two_parity R d geometry two nonbase v).mp odd,notFive⟩
  · intro a _ b _ same
    exact Subtype.ext same
end Two

end
end FourColor.OriginalOddDefectBudget
