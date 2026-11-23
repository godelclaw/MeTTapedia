import MettapediaFourColor.TwoTipBalancedCut
import MettapediaFourColor.TwoTipIndependentWitness
import MettapediaFourColor.TwoTipOuterSeparation
import MettapediaFourColor.TwoTipRepeatedExtraContinuation
import MettapediaFourColor.NativeSimpleNormalization

/-!
# Both distinct-extra alternatives supply a strict continuation

A rigid chord supplies the balanced pentagonal cut. Independent hats
supply the simultaneous cluster quotient, its entire native admission,
and complete paired fan reconstruction. Distinct extras force a simple
outer boundary and exclude hub four-cycles also for adjacent tips.
Separated tips with a repeated extra use the two-shore continuation.
Both strict parent induction hypotheses remain explicit.
-/
namespace FourColor.TwoTipSeparatedContinuation

open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EulerianSphere GoertzelV24FaceDualConnectedness
open TwoTipHatChordSupply (NoFour)
open TwoTipOuterIncidence (extraAt tip)
open TwoTipIndependentCluster (Independent)
open TwoTipIndependentNormalForm (Form map core)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V W E : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype E] [DecidableEq E] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G) (noFour : NoFour N)
  (distinct : extraAt N 0 ≠ extraAt N (tip N))
  (pos : 1 ≤ N.k) (proper : N.k ≤ 3)
  (parent : RotationSystem.{0, 0, 0} W E) (size : Nat.card G.Dart ≤ Nat.card parent.D)
  (smaller : NativeTwoSeamContinuation.Smaller parent)

include noFour distinct size smaller in
theorem independent_colourable_of_distinct (independent : Independent N) : G.Colorable 4 := by
  rcases TwoTipIndependentNormalForm.supplied N noFour distinct independent with solved | ready
  · exact TwoTipIndependentWitness.reconstruct_of_independent N independent solved.some
  obtain ⟨F⟩ := ready
  let : Finite F.Dart := F.finite
  let : Fintype F.Dart := Fintype.ofFinite _
  let : DecidableEq F.Dart := F.decEq
  obtain ⟨root,_⟩ := F.onto none
  let R := map N F root
  let c := core N noFour distinct independent F
  let palette : Fin 4 ≃ Color := (Fintype.equivFinOfCardEq (by decide)).symm
  have closed (C : (rotationPrimalGraph R).Coloring (Fin 4)) : G.Colorable 4 :=
    TwoTipIndependentWitness.reconstruct_of_independent N independent
      (TwoTipIndependentNormalForm.quotient_colour N noFour distinct independent F root
        ((rotationPrimalGraph R).recolorOfEmbedding palette.toEmbedding C)).some
  rcases NativeSimpleNormalization.normalize R c
      (TwoTipIndependentNormalForm.geometry N F root)
      (TwoTipIndependentNormalForm.upper N noFour distinct independent F root)
      (TwoTipIndependentNormalForm.remote N noFour distinct independent F root)
      (TwoTipIndependentNormalForm.odd_budget N noFour distinct independent F root)
      (TwoTipIndependentNormalForm.low N noFour distinct independent F root)
      (TwoTipIndependentNormalForm.away N noFour distinct independent F root) with solved | child
  · exact closed solved.some
  obtain ⟨F',_⟩ := child
  have pass : Nat.card F'.map.D ≤ Nat.card R.D := by
    simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le R F'
  have strict : Nat.card R.D < Nat.card parent.D :=
    (TwoTipIndependentNormalForm.strict N F).trans_le size
  have colour := smaller F'.map F'.core F'.geometry F'.minimum F'.upper F'.remote F'.odd F'.low
    (pass.trans_lt strict)
  obtain ⟨whole,_⟩ := F'.reconstruct colour.some
  exact closed whole

include noFour distinct size smaller in
private theorem colourable_of_outer_disk : G.Colorable 4 := by
  by_cases independent : Independent N
  · exact independent_colourable_of_distinct N noFour distinct parent size smaller independent
  unfold Independent at independent
  push Not at independent
  obtain ⟨i,j,rigidI,rigidJ,edge⟩ := independent
  exact TwoTipPentagonalContinuation.colourable N
    (TwoTipBalancedCut.supplied_of_rigid N noFour distinct i j rigidI rigidJ edge)
    parent size smaller

include distinct size smaller in
theorem colourable_of_distinct : G.Colorable 4 :=
  colourable_of_outer_disk N (TwoTipOuterSeparation.no_four_of_distinct N distinct)
    distinct parent size smaller

include distinct pos proper size smaller in
theorem colourable : G.Colorable 4 :=
  colourable_of_outer_disk N (TwoTipOuterSeparation.no_four N pos proper distinct)
    distinct parent size smaller

include N size smaller in
theorem colourable_all (sources : NativeSourceReturnFrontier.SourceSmaller parent) :
    G.Colorable 4 := by
  by_cases adjacent : N.k = 0 ∨ N.k = 4
  · exact colourable_of_distinct N (TwoTipOuterSeparation.distinct_of_adjacent N adjacent)
      parent size smaller
  by_cases shared : extraAt N 0 = extraAt N (tip N)
  · exact TwoTipRepeatedExtraContinuation.colourable N shared (by omega)
      (by have := N.bound; omega) parent size smaller sources
  · exact colourable_of_distinct N shared parent size smaller

end
end FourColor.TwoTipSeparatedContinuation
