import MettapediaFourColor.OriginalLowOddPaidFold
import MettapediaFourColor.OriginalLowOddTwoCleanup

/-!
# The paid ear and legal fold supply a source-admitted normalized child

Original labels are derived through the complete actual composite and
its two-star cleanup. The output has exact source graph image, connected
fibres, singleton exterior and compatible complete reconstruction. It is
strictly smaller in actual darts. No successful child or colouring is
assumed. The legal-fold geometry is the explicit operation domain.
-/
namespace FourColor.SourcePaidFoldContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeSimpleCore

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [G.LocallyFinite]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3)
  (e : (NativeThreeStar.reduced R d geometry three).D)
  (four : degree (NativeThreeStar.reduced R d geometry three)
    ((NativeThreeStar.reduced R d geometry three).vertOf e) = 4)
  (minimum : ∀ v, 3 ≤ degree (NativeThreeStar.reduced R d geometry three) v)
  (legal : EulerianFourStar.LegalPair (NativeThreeStar.reduced R d geometry three) e)
  (atPaid : ((NativeThreeStar.reduced R d geometry three).vertOf e).val =
    NativeThreeStar.neighbour R d 1)
  (atCore : EulerianFourStar.neighbour (NativeThreeStar.reduced R d geometry three) e 0 =
    NativeThreeStar.project R d geometry three (NativeThreeStar.neighbour R d 0))
  (paidFive : degree R (NativeThreeStar.neighbour R d 1) = 5)
  (otherUpper : degree R (NativeThreeStar.neighbour R d 2) ≤ 6)

local notation "S" => NativeThreeStar.reduced R d geometry three
local notation "oldCore" => NativeThreeStar.neighbour R d 0
local notation "Q₁" => NativeThreeStar.project R d geometry three
local notation "C" => Q₁ oldCore
local notation "Q₂" => EulerianFourStar.vertexLabel S e legal
local notation "T" => EulerianFourStar.reduced S e
  (NativeThreeStar.sphere_reduced R d geometry three) four minimum legal
local notation "nextCore" => Q₂ C
local notation "transfer" => Q₂ ∘ Q₁

include atPaid atCore paidFive otherUpper in
theorem supplied (upper : ∀ v, v ≠ oldCore → degree R v ≤ 6)
    (remote : ∀ v, v ≠ oldCore → ¬ (rotationPrimalGraph R).Adj oldCore v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R oldCore).card ≤ 12)
    (simple : Away R oldCore) (A : OriginalLowOddAncestry.Data G R oldCore) (q : X → V)
    (old : ∀ v, v ≠ oldCore → q (A.vertex v) = v)
    (observed : G.map q = rotationPrimalGraph R) (onto : Function.Surjective q)
    (single : SourceConnectedFibres.SingleCore q oldCore)
    (fibres : SourceConnectedFibres.Connected G q) :
    (rotationPrimalGraph R).Colorable 4 ∨
      ∃ F : NativeSourceNormalization.Form T, Away F.map F.core ∧
        ∃ B : OriginalLowOddAncestry.Data G F.map F.core,
          (∀ v, B.vertex v = A.vertex (F.vertexMap v).val.val) ∧
          (∀ v, v ≠ F.core → (F.quotient ∘ transfer ∘ q) (B.vertex v) = v) ∧
          G.map (F.quotient ∘ transfer ∘ q) = rotationPrimalGraph F.map ∧
          SourceConnectedFibres.SingleCore (F.quotient ∘ transfer ∘ q) F.core ∧
          SourceConnectedFibres.Connected G (F.quotient ∘ transfer ∘ q) ∧
          Function.Surjective (F.quotient ∘ transfer ∘ q) ∧
          Nat.card F.map.D < Nat.card R.D ∧
          (∀ colour : (rotationPrimalGraph F.map).Coloring (Fin 4),
            ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
              ∀ v, full (F.vertexMap v).val.val = colour v) := by
  let nextA := OriginalLowOddPaidFold.data R d geometry three e four minimum legal atPaid atCore
    paidFive otherUpper A
  have nextReadback := OriginalLowOddPaidFold.readback R d geometry three e four minimum legal
    atPaid atCore paidFive otherUpper A q old
  have nextUpper := OriginalLowOddPaidFold.upper R d geometry three e four minimum legal
    atCore upper
  have nextRemote := OriginalLowOddPaidFold.remote R d geometry three e four minimum legal
    atCore remote
  have paid := OriginalLowOddPaidFold.odd_budget R d geometry three e four minimum legal
    atCore paidFive
  have nextOdd : (NativeCoreParity.oddOutside T nextCore).card ≤ 12 := by omega
  have oldSimple := NativeSimpleMoves.three R oldCore geometry d three
    (NativeThreeStar.neighbour_away R d 0) simple
  have nextSimple : Away T nextCore := by
    have first : Away S (EulerianFourStar.neighbour S e 0) := by
      simpa only [atCore] using oldSimple
    simpa only [atCore] using NativeSimpleMoves.four S
      (NativeThreeStar.sphere_reduced R d geometry three) e four minimum legal first
  have low : ∃ v, (rotationPrimalGraph T).Adj nextCore v ∧ degree T v ≤ 4 := by
    have first : ∀ v, v ≠ EulerianFourStar.neighbour S e 0 → degree S v ≤ 6 := by
      simpa only [atCore] using NativeCoreThreeStar.upper R d geometry three upper
    simpa only [atCore] using NativeCoreFourUpper.supplied_low S e
      (NativeThreeStar.sphere_reduced R d geometry three) four minimum legal first
  have nextSphere := EulerianFourStar.sphere_reduced S e
    (NativeThreeStar.sphere_reduced R d geometry three) four minimum legal
  rcases OriginalLowOddTwoCleanup.normalize T nextCore nextSphere nextUpper nextRemote nextOdd
      low nextSimple nextA (transfer ∘ q) nextReadback with solved | normalized
  · obtain ⟨full,_⟩ := OriginalLowOddPaidFold.reconstruct R d geometry three e four minimum
      legal solved.some
    exact Or.inl ⟨full⟩
  · obtain ⟨F,faithful,coreImage,B,labels,sourceReadback⟩ := normalized
    have actualGraph : G.map (transfer ∘ q) = rotationPrimalGraph T :=
      OriginalLowOddPaidFold.source_graph R d geometry three e four minimum legal q observed
    have graphFinal : G.map (F.quotient ∘ transfer ∘ q) = rotationPrimalGraph F.map := by
      rw [show F.quotient ∘ transfer ∘ q = F.quotient ∘ (transfer ∘ q) from rfl,
        ← SimpleGraph.map_map,actualGraph,F.graph_image]
    have firstSingle := OriginalLowOddPaidFold.source_single R d geometry three e legal atCore
      q single
    have singleFinal := SourceConnectedFibres.single_comp (transfer ∘ q) nextCore firstSingle
      F.quotient F.core F.single_core coreImage
    have firstFibres := OriginalLowOddPaidFold.source_fibres R d geometry three e legal
      q observed fibres
    have fibresFinal : SourceConnectedFibres.Connected G (F.quotient ∘ transfer ∘ q) := by
      apply SourceConnectedFibres.comp G (transfer ∘ q) firstFibres F.quotient
      rw [actualGraph]
      exact F.connected_fibres
    have normalizeOnto : Function.Surjective F.quotient := fun v =>
      ⟨F.vertexMap v,F.retained v⟩
    have finalOnto := normalizeOnto.comp
      (OriginalLowOddPaidFold.source_onto R d geometry three e legal q onto)
    have strict : Nat.card F.map.D < Nat.card R.D := by
      have le := NativeTwoNormalization.size_le T F.toNative
      have drop := OriginalLowOddPaidFold.dart_count R d geometry three e four minimum legal
      simp only [Nat.card_eq_fintype_card] at drop ⊢
      omega
    refine Or.inr ⟨F,faithful,B,labels,sourceReadback,graphFinal,singleFinal,fibresFinal,
      finalOnto,strict,?_⟩
    intro colour
    obtain ⟨middle,restore⟩ := F.reconstruct colour
    obtain ⟨full,restoreFirst⟩ := OriginalLowOddPaidFold.reconstruct R d geometry three e
      four minimum legal middle
    exact ⟨full,fun v => (restoreFirst (F.vertexMap v)).trans (restore v)⟩

end
end FourColor.SourcePaidFoldContinuation
