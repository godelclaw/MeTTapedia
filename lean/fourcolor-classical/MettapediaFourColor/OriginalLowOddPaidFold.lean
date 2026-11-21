import MettapediaFourColor.OriginalLowOddAncestry
import MettapediaFourColor.NativeCoreFourSharedLoss
import MettapediaFourColor.NativeSourceFoldFibres
import MettapediaFourColor.SourceEarAbsorption
import MettapediaFourColor.NativePaidThreeReduction

/-!
# A paid ear followed by a core fold restores original odd ancestry

Deleting the ear can make its formerly six-valent neighbour odd. The
adjacent formerly five-valent vertex is now four-valent. In a legal core
fold there, the new odd vertex is a retained common neighbour and loses
two incidences, so it has degree at most three. The composite operation
therefore preserves the original low-odd invariant even when the
intermediate ear deletion does not. Actual original labels are retained.
-/
namespace FourColor.OriginalLowOddPaidFold

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [G.LocallyFinite]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3)

local notation "S" => NativeThreeStar.reduced R d geometry three
local notation "oldCore" => NativeThreeStar.neighbour R d 0
local notation "C" => NativeThreeStar.project R d geometry three oldCore
local notation "Q₁" => NativeThreeStar.project R d geometry three

variable (e : (NativeThreeStar.reduced R d geometry three).D)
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

local notation "T" => EulerianFourStar.reduced S e
  (NativeThreeStar.sphere_reduced R d geometry three) four minimum legal
local notation "Q₂" => EulerianFourStar.vertexLabel S e legal


def data (A : OriginalLowOddAncestry.Data G R oldCore) :
    OriginalLowOddAncestry.Data G T (Q₂ C) where
  vertex v := A.vertex v.val.val
  injective := A.injective.comp (Subtype.val_injective.comp Subtype.val_injective)
  odd v away odd := by
    have intermediateAway : v.val ≠ C := by
      have other := NativeCoreFourUpper.original_away S e legal v
        (by simpa only [atCore] using away)
      simpa only [atCore] using other
    have originalAway := NativeCoreThreeStar.original_away R d geometry three v.val
      intermediateAway
    have middleOdd := (NativeCoreParity.four_parity S e
      (NativeThreeStar.sphere_reduced R d geometry three) four minimum legal v
      (by simpa only [atCore] using away)).mp odd
    have lastBalance := NativeCoreFourUpper.degree_balance S e
      (NativeThreeStar.sphere_reduced R d geometry three) four minimum legal v
      (by simpa only [atCore] using away)
    have firstBalance := NativeThreeStar.degree_loss R d geometry three v.val
    by_cases oldOdd : Odd (degree R v.val.val)
    · rcases A.odd v.val.val originalAway oldOdd with five | low
      · exact Or.inl five
      · exact Or.inr (by omega)
    · have near : (rotationPrimalGraph R).Adj (R.vertOf d) v.val.val := by
        by_contra far
        rw [ite_eq_right far,Nat.add_zero] at firstBalance
        exact oldOdd (firstBalance ▸ middleOdd)
      have adjacent := near
      obtain ⟨a,source,target⟩ := near
      obtain ⟨i,same⟩ := NativeThreeStar.hub_dart R d geometry three a source
      have value : NativeThreeStar.neighbour R d i = v.val.val :=
        (congrArg (fun x => R.vertOf (R.alpha x)) same).trans target
      have atOther : NativeThreeStar.neighbour R d 2 = v.val.val := by
        fin_cases i
        · exact (originalAway value.symm).elim
        · have five : degree R v.val.val = 5 := by rw [← value]; exact paidFive
          exact (oldOdd (by rw [five]; decide)).elim
        · exact value
      have middleLow : degree S v.val ≤ 5 := by
        rw [ite_eq_left adjacent] at firstBalance
        have bound : degree R v.val.val ≤ 6 := by rw [← atOther]; exact otherUpper
        omega
      have atStar : (rotationPrimalGraph S).Adj ((S).vertOf e) v.val := by
        apply (NativeThreeStar.induced_adjacency R d geometry three _ _).mpr
        rw [atPaid,← atOther]
        exact NativeThreeStar.neighbour_adj R d geometry three 1 2 (by decide)
      have coreEdge : (rotationPrimalGraph S).Adj (EulerianFourStar.neighbour S e 0)
          v.val := by
        rw [atCore]
        apply (NativeThreeStar.induced_adjacency R d geometry three _ _).mpr
        rw [NativeCoreThreeStar.core_value,← atOther]
        exact NativeThreeStar.neighbour_adj R d geometry three 0 2 (by decide)
      have loss := NativeCoreFourSharedLoss.loss S e
        (NativeThreeStar.sphere_reduced R d geometry three) four minimum legal v
        (by simpa only [atCore] using away) atStar coreEdge
      exact Or.inr (by omega)


theorem readback (A : OriginalLowOddAncestry.Data G R oldCore) (q : X → V)
    (old : ∀ v, v ≠ oldCore → q (A.vertex v) = v) :
    ∀ v, v ≠ Q₂ C → (Q₂ ∘ Q₁ ∘ q)
      ((data R d geometry three e four minimum legal atPaid atCore paidFive otherUpper A).vertex v)
        = v := by
  intro v away
  have intermediateAway : v.val ≠ C := by
    have other := NativeCoreFourUpper.original_away S e legal v
      (by simpa only [atCore] using away)
    simpa only [atCore] using other
  have originalAway := NativeCoreThreeStar.original_away R d geometry three v.val
    intermediateAway
  change Q₂ (Q₁ (q (A.vertex v.val.val))) = v
  rw [old v.val.val originalAway]
  have retained : Q₁ v.val.val = v.val := by
    apply Subtype.ext
    exact NativeThreeStar.project_value R d geometry three v.val.val
      ((NativeThreeStar.retained_vertex_iff R d geometry three v.val.val).mp v.val.property)
  rw [retained]
  exact Subtype.ext (EulerianFourStar.label_retained S e v)

include atCore in
theorem source_single (q : X → V) (old : SourceConnectedFibres.SingleCore q oldCore) :
    SourceConnectedFibres.SingleCore (Q₂ ∘ Q₁ ∘ q) (Q₂ C) := by
  have earMarker := SourceEarAbsorption.hub_image R d geometry three
  have firstSingle : SourceConnectedFibres.SingleCore Q₁ C := by
    rw [← earMarker]
    exact NativeSourceThreeFibres.single_core R d geometry three
  have first := SourceConnectedFibres.single_comp q oldCore old Q₁ C firstSingle rfl
  have marked : Q₂ ((S).vertOf e) = Q₂ C := by
    apply Subtype.ext
    change EulerianFourStar.label S e ((S).vertOf e) = EulerianFourStar.label S e C
    rw [EulerianFourStar.label_hub,← atCore,EulerianFourStar.label_first]
  apply SourceConnectedFibres.single_comp (Q₁ ∘ q) C first Q₂ (Q₂ C) _ rfl
  rw [← marked]
  exact NativeSourceFoldFibres.single_core S e legal

omit [G.LocallyFinite] in
theorem source_graph (q : X → V) (old : G.map q = rotationPrimalGraph R) :
    G.map (Q₂ ∘ Q₁ ∘ q) = rotationPrimalGraph T :=
  NativeSourceFold.source_graph S e (NativeThreeStar.sphere_reduced R d geometry three)
    four minimum legal G (Q₁ ∘ q) (NativeSourceThree.source_graph R d geometry three G q old)

omit [G.LocallyFinite] in
theorem source_fibres (q : X → V) (observed : G.map q = rotationPrimalGraph R)
    (old : SourceConnectedFibres.Connected G q) :
    SourceConnectedFibres.Connected G (Q₂ ∘ Q₁ ∘ q) := by
  have first := SourceEarAbsorption.original_fibres R d geometry three G q observed old
  apply SourceConnectedFibres.comp G (Q₁ ∘ q) first Q₂
  rw [NativeSourceThree.source_graph R d geometry three G q observed]
  exact NativeSourceFoldFibres.connected_fibres S e legal

theorem source_onto (q : X → V) (old : Function.Surjective q) :
    Function.Surjective (Q₂ ∘ Q₁ ∘ q) :=
  (EulerianFourStar.vertexLabel_surjective S e legal).comp
    ((NativeThreeStar.project_surjective R d geometry three).comp old)

theorem dart_count : Nat.card (T).D + 18 = Nat.card R.D := by
  have first := NativeThreeStar.dart_count R d geometry three
  have last := EulerianFourStar.reduced_dart_count S e
    (NativeThreeStar.sphere_reduced R d geometry three) four minimum legal
  simp only [Nat.card_eq_fintype_card]
  omega

theorem reconstruct (colour : (rotationPrimalGraph T).Coloring (Fin 4)) :
    ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
      ∀ v : EulerianFourStar.FoldVertex S e, full v.val.val = colour v := by
  obtain ⟨middle,restoreFold⟩ := FourFoldFourColouring.reconstruct S e
    (NativeThreeStar.sphere_reduced R d geometry three) four minimum legal colour
  obtain ⟨full,restoreEar⟩ := NativeThreeStar.reconstruct R d geometry three middle
  refine ⟨full,fun v => ?_⟩
  rw [restoreEar,restoreFold v.val v.property.1]
  exact congrArg colour (Subtype.ext (EulerianFourStar.label_retained S e v))

include atCore paidFive in
theorem odd_budget : (NativeCoreParity.oddOutside T (Q₂ C)).card + 1 ≤
    (NativeCoreParity.oddOutside R oldCore).card := by
  have first := NativePaidThreeReduction.paid_budget R d geometry three
    ⟨1,by decide,by rw [paidFive]; decide⟩
  have last := NativeCoreParity.four_budget S e
    (NativeThreeStar.sphere_reduced R d geometry three) four minimum legal
  rw [atCore] at last
  omega

include atCore in
theorem upper (old : ∀ v, v ≠ oldCore → degree R v ≤ 6) :
    ∀ v, v ≠ Q₂ C → degree T v ≤ 6 := by
  have middle := NativeCoreThreeStar.upper R d geometry three old
  have same : ∀ v, v ≠ EulerianFourStar.neighbour S e 0 → degree S v ≤ 6 := by
    simpa only [atCore] using middle
  simpa only [atCore] using NativeCoreFourUpper.upper S e
    (NativeThreeStar.sphere_reduced R d geometry three) four minimum legal same

include atCore in
theorem remote (old : ∀ v, v ≠ oldCore →
    ¬ (rotationPrimalGraph R).Adj oldCore v → 5 ≤ degree R v) :
    ∀ v, v ≠ Q₂ C → ¬ (rotationPrimalGraph T).Adj (Q₂ C) v → 5 ≤ degree T v := by
  have middle := NativeCoreThreeStar.remote_minimum R d geometry three old
  have same : ∀ v, v ≠ EulerianFourStar.neighbour S e 0 →
      ¬ (rotationPrimalGraph S).Adj (EulerianFourStar.neighbour S e 0) v → 5 ≤ degree S v := by
    simpa only [atCore] using middle
  simpa only [atCore] using NativeCoreFourFold.remote_minimum S e
    (NativeThreeStar.sphere_reduced R d geometry three) four minimum legal same

end
end FourColor.OriginalLowOddPaidFold
