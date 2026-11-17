import MettapediaFourColor.NativeTightEightWheelSupply
import MettapediaFourColor.MatchedWheelFreeIncidence
import MettapediaFourColor.MatchedWheelOddBudget
import MettapediaFourColor.MatchedWheelLocalFrame
import MettapediaFourColor.NativeSimpleNormalization

/-!
# Four jointly removed ears return to strict native induction

The actual eight-wheel consumes the core-local geometric filling law.
Eight odd petals disappear and at most four distinct free vertices can
change parity, leaving at most ten noncore odd vertices. The normalized
quotient has a low fringe, strict original dart descent and a complete
shared colouring reconstruction. The strict induction hypothesis remains
explicit; universal propagation of the induction domain is separate.
-/
namespace FourColor.NativeTightEightContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeJointEarSupply NativeTightEarInterface

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
    (rotationPrimalGraph R).Adj v w → degree R w = 6)
  (noPair : ∀ d ∈ marked R core, R.rho (R.rho d) ∉ marked R core)
  (tight : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6)
  (noShared : ¬ Shared R core) (away : NativeSimpleCore.Away R core)

include geometry degrees remote isolated noPair tight noShared away in
theorem supplied (four : (threes R core).card = 4)
    (smaller : NativeTwoSeamContinuation.Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨F⟩ := NativeTightEarBatch.supplied R core geometry isolated
  let simple := NativeTightEightWheelSupply.simple R core geometry degrees remote isolated noPair
    tight noShared away F
  let source := NativeSimpleRealization.data F.map simple
  let spherical := NativeSimpleRealization.sphere F.map simple F.geometry
  let tri := NativeTightEightWheelSupply.triangular R core geometry degrees remote isolated noPair
    tight noShared away F
  have compare (v : F.Vertex) : (rotationPrimalGraph F.map).degree v = degree F.map v :=
    ((rotationPrimalGraph F.map).degree_instance_independent v _ _).trans
      (NativeSimpleRealization.degree F.map simple v)
  let marker := NativeTightEarBatch.marker R core F
  obtain ⟨eight,outside,_⟩ := NativeTightEightCutGeometry.profile
    R core geometry degrees remote isolated noPair tight noShared away F four
  have originalOdd : MatchedWheelOddBudget.originalOdd (G := rotationPrimalGraph F.map) =
      NativeCoreParity.oddOutside F.map marker := by
    ext v
    simp only [MatchedWheelOddBudget.originalOdd,NativeCoreParity.oddOutside,
      Finset.mem_filter,Finset.mem_univ,true_and,compare]
    by_cases same : v = marker
    · subst v
      rw [NativeTightEarBatch.core_degree R core geometry degrees remote tight F,four]
      norm_num
    · exact (and_iff_right same).symm
  have fourteen : (MatchedWheelOddBudget.originalOdd (G := rotationPrimalGraph F.map)).card =
      14 := by
    rw [originalOdd,NativeTightEarBatch.odd_exact R core geometry degrees remote isolated
      tight noShared F,four]
  rcases NativeTightEightWheelSupply.supplied R core geometry degrees remote isolated noPair
      tight noShared away F four with solved | pending
  · exact solved
  obtain ⟨P,width,hub,petals,freeBound,boundary,N,pending⟩ := pending
  let : Finite N.Dart := N.finite
  let : Fintype N.Dart := Fintype.ofFinite _
  let : DecidableEq N.Dart := N.decEq
  obtain ⟨point,atFree,atCore,geometry',strict,restore⟩ := pending
  let S := NativeTriangularRealization.rotation N.toForm point
  let next := S.vertOf (S.alpha point)
  have coreLabel : MatchedWheelNativeFrame.labels source tri P N spherical boundary next =
      CoreWheelRemote.quotient P P.hub := atCore
  have oldUpper (v : F.Vertex) (different : v ≠ P.hub) :
      (rotationPrimalGraph F.map).degree v ≤ 6 := by
    rcases outside v (by simpa only [hub] using different) with h | h <;> omega
  have oldRemote (v : F.Vertex) (_different : v ≠ P.hub)
      (_far : ¬ (rotationPrimalGraph F.map).Adj P.hub v) :
      5 ≤ (rotationPrimalGraph F.map).degree v := by
    by_cases same : v = marker
    · rw [same,eight]; omega
    · rcases outside v same with h | h <;> omega
  have frame := MatchedWheelLocalFrame.frame source tri P N point spherical boundary
    oldUpper oldRemote next coreLabel
  have lowDegree := MatchedWheelFreeIncidence.native_low source tri P N spherical boundary
    point point 0 atFree (oldUpper _ (P.free_ne_hub 0))
  have low : ∃ v, (rotationPrimalGraph S).Adj next v ∧ degree S v ≤ 4 := by
    exact ⟨S.vertOf point,(show (rotationPrimalGraph S).Adj (S.vertOf point) next from
      ⟨point,rfl,rfl⟩).symm,lowDegree⟩
  have paid := MatchedWheelOddBudget.joint_budget source tri P N spherical boundary point next
    coreLabel (fun i => by rw [petals i]; decide)
  rw [fourteen,width] at paid
  change (NativeCoreParity.oddOutside S next).card + 8 ≤
    14 + (MatchedWheelOddBudget.frees P).card at paid
  have sharedFree : (MatchedWheelOddBudget.frees P).card ≤ 4 := freeBound
  have ten : (NativeCoreParity.oddOutside S next).card ≤ 10 := by omega
  have odd : (NativeCoreParity.oddOutside S next).card ≤ 12 := ten.trans (by decide)
  have nextAway := MatchedWheelNativeFrame.away source tri P N point spherical boundary
    next coreLabel
  have smallColour : (rotationPrimalGraph S).Colorable 4 := by
    rcases NativeSimpleNormalization.normalize S next geometry' frame.1 frame.2 odd low nextAway
        with solved | normalized
    · exact solved
    · obtain ⟨B,_simple⟩ := normalized
      have size : Nat.card B.map.D ≤ Nat.card S.D := by
        simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le S B
      have colour := smaller B.map B.core B.geometry B.minimum B.upper B.remote B.odd B.low
        (size.trans_lt strict)
      obtain ⟨full,_⟩ := B.reconstruct colour.some
      exact ⟨full⟩
  obtain ⟨full,_⟩ := restore smallColour.some
  exact ⟨full⟩

end
end FourColor.NativeTightEightContinuation
