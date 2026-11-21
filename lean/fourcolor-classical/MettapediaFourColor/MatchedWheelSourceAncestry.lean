import MettapediaFourColor.MatchedWheelFreeIncidence
import MettapediaFourColor.MatchedWheelOddBudget
import MettapediaFourColor.OriginalLowOddAncestry

/-!
# Original odd ancestry through every normalized matched wheel

Free attachments lose at least two actual incidences. Every other
exterior degree is unchanged. Thus no retained vertex loses exactly
one incidence, including when core-parallel edges survive normalization.
Original labels and low-odd ancestry are needed only outside the absorbed
cluster. They supply the invariant after the whole wheel operation.
-/
namespace FourColor.MatchedWheelSourceAncestry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap
open ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [Fintype X] [DecidableEq X]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  (rotation : Data G) (tri : Triangular rotation) (P : MatchedWheelOccurrence.Data G)
  (F : MatchedWheelFacialNormalization.Form rotation tri P)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

variable (outer : F.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (boundary : (G.induce (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected)

local notation "S" => NativeTriangularRealization.rotation F.toForm outer
local notation "Q" => CoreWheelRemote.quotient P
local notation "L" => MatchedWheelNativeFrame.labels rotation tri P F sphere boundary
local notation "originalVertex" => MatchedWheelOddBudget.originalVertex rotation tri P F

include sphere boundary in
theorem no_one_loss (point : F.Dart) (u : X) (away : Q u ≠ Q P.hub)
    (atVertex : Q (F.projection point).val.fst = Q u) :
    ¬ (degree S ((S).vertOf point) + 1 = G.degree u) := by
  intro loss
  by_cases free : ∃ i, u = P.free i
  · obtain ⟨i,rfl⟩ := free
    have bound := MatchedWheelFreeIncidence.free_digons_at_least_two rotation tri P i
    have balance := MatchedWheelFacialCounts.degree_balance rotation tri P F sphere boundary
      outer point (P.free i) away atVertex
    omega
  · have notFree : ∀ i, u ≠ P.free i := by simpa only [not_exists] using free
    have same := MatchedWheelFacialCounts.outside_exact rotation tri P F sphere boundary
      outer point u away atVertex notFree
    omega

include sphere boundary in
theorem five_parent (point : F.Dart) (u : X) (away : Q u ≠ Q P.hub)
    (atVertex : Q (F.projection point).val.fst = Q u) (upper : G.degree u ≤ 6)
    (five : degree S ((S).vertOf point) = 5) : G.degree u = 5 := by
  have balance := MatchedWheelFacialCounts.degree_balance rotation tri P F sphere boundary
    outer point u away atVertex
  have excluded := no_one_loss rotation tri P F outer sphere boundary point u away atVertex
  omega

variable (core : Orbit F.map.node)
  (atCore : MatchedWheelNativeFrame.labels rotation tri P F sphere boundary core =
    CoreWheelRemote.quotient P P.hub)

include sphere boundary atCore in
theorem original_outside (v : Orbit F.map.node) (away : v ≠ core) :
    Q (originalVertex v) ≠ Q P.hub ∧ originalVertex v ∉ P.cluster := by
  have outside : Q (originalVertex v) ≠ Q P.hub := by
    intro same
    apply away
    apply (L).injective
    rw [MatchedWheelOddBudget.original_label rotation tri P F sphere boundary v,same,atCore]
  refine ⟨outside,?_⟩
  intro member
  exact outside ((JointWheelQuotient.quotient_eq_hub_iff (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P) () _).mpr member)

variable {Y : Type} (original : SimpleGraph Y) [original.LocallyFinite]
  (label : X → Y) (injective : Function.Injective label)
  (oldOdd : ∀ x, x ∉ P.cluster → Odd (G.degree x) →
    original.degree (label x) = 5 ∨ G.degree x ≤ 3)
  (upper : ∀ x, x ∉ P.cluster → G.degree x ≤ 6)

include sphere boundary atCore in
def data : OriginalLowOddAncestry.Data original S core where
  vertex v := label (originalVertex v)
  injective := injective.comp
    (MatchedWheelOddBudget.original_injective rotation tri P F sphere boundary)
  odd v away odd := by
    obtain ⟨different,outside⟩ := original_outside rotation tri P F sphere boundary core
      atCore v away
    let point := (Quotient.exists_rep v).choose
    have representative : (S).vertOf point = v := (Quotient.exists_rep v).choose_spec
    have oldUpper := upper (originalVertex v) outside
    by_cases low : degree S v ≤ 3
    · exact Or.inr low
    have bound := MatchedWheelNativeFrame.projected_upper rotation tri P F outer sphere boundary
      point (originalVertex v) rfl different
    rw [representative] at bound
    have five : degree S v = 5 := by
      obtain ⟨k,parity⟩ := odd
      omega
    have oldFive := five_parent rotation tri P F outer sphere boundary point (originalVertex v)
      different rfl oldUpper (representative ▸ five)
    rcases oldOdd (originalVertex v) outside (by rw [oldFive]; decide) with paid | small
    · exact Or.inl paid
    · omega

include sphere boundary atCore in
theorem readback (source : Y → X)
    (old : ∀ x, x ∉ P.cluster → source (label x) = x) :
    ∀ v, v ≠ core →
      (fun x => (L).symm (Q (source x)))
        ((data rotation tri P F outer sphere boundary core atCore original label injective
          oldOdd upper).vertex v) = v := by
  intro v away
  have outside := (original_outside rotation tri P F sphere boundary core atCore v away).2
  change (L).symm (Q (source (label (originalVertex v)))) = v
  rw [old _ outside,← MatchedWheelOddBudget.original_label rotation tri P F sphere boundary v]
  exact (L).symm_apply_apply v

end
end FourColor.MatchedWheelSourceAncestry
