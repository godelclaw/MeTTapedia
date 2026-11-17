import MettapediaFourColor.NativeTightSixWheelSupply
import MettapediaFourColor.MatchedWheelFreeIncidence
import MettapediaFourColor.MatchedWheelOddBudget
import MettapediaFourColor.NativeSimpleNormalization

/-!
# A tight three-ear region returns to strict native induction

Joint deletion supplies a simple five/six sphere. Its exposed all-five
six-wheel has six odd petals and at most three shared free vertices.
The actual wheel quotient therefore has at most nine noncore odd
vertices and a supplied low fringe. Normalization restores the minimum
degree, and a strictly smaller admitted map reconstructs the whole
original colouring. The strict induction hypothesis remains explicit.
-/
namespace FourColor.NativeTightSixContinuation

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
theorem supplied (three : (threes R core).card = 3)
    (smaller : NativeTwoSeamContinuation.Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨F⟩ := NativeTightEarBatch.supplied R core geometry isolated
  let simple := NativeTightSixWheelSupply.simple R core geometry degrees remote isolated noPair
    tight noShared away F
  let source := NativeSimpleRealization.data F.map simple
  let spherical := NativeSimpleRealization.sphere F.map simple F.geometry
  let tri := NativeTightSixWheelSupply.triangular R core geometry degrees remote isolated noPair
    tight noShared away F
  have compare (v : F.Vertex) : (rotationPrimalGraph F.map).degree v = degree F.map v :=
    ((rotationPrimalGraph F.map).degree_instance_independent v _ _).trans
      (NativeSimpleRealization.degree F.map simple v)
  have fiveSix : ∀ v, (rotationPrimalGraph F.map).degree v = 5 ∨
      (rotationPrimalGraph F.map).degree v = 6 := by
    intro v
    rw [compare]
    by_cases same : v = NativeTightEarBatch.marker R core F
    · right
      rw [same,NativeTightEarBatch.core_degree R core geometry degrees remote tight F,three]
    · exact NativeTightEarBatch.outside_degrees R core geometry degrees remote isolated
        noShared F v same
  rcases NativeTightSixWheelSupply.supplied R core geometry degrees remote isolated noPair
      tight noShared away F three with solved | pending
  · exact solved
  obtain ⟨P,width,petals,freeBound,boundary,N,pending⟩ := pending
  let : Finite N.Dart := N.finite
  let : Fintype N.Dart := Fintype.ofFinite _
  let : DecidableEq N.Dart := N.decEq
  obtain ⟨point,atFree,atCore,geometry',strict,restore⟩ := pending
  let S := NativeTriangularRealization.rotation N.toForm point
  let next := S.vertOf (S.alpha point)
  have coreLabel : MatchedWheelNativeFrame.labels source tri P N spherical boundary next =
      CoreWheelRemote.quotient P P.hub := atCore
  have frame := MatchedWheelNativeFrame.frame source tri P N point spherical boundary fiveSix
    next coreLabel
  have lowDegree := MatchedWheelFreeIncidence.native_low source tri P N spherical boundary
    point point 0 atFree (by rcases fiveSix (P.free 0) with h | h <;> omega)
  have low : ∃ v, (rotationPrimalGraph S).Adj next v ∧ degree S v ≤ 4 := by
    exact ⟨S.vertOf point,(show (rotationPrimalGraph S).Adj (S.vertOf point) next from
      ⟨point,rfl,rfl⟩).symm,lowDegree⟩
  have paid := MatchedWheelOddBudget.joint_budget source tri P N spherical boundary point next
    coreLabel (fun i => by rw [petals i]; decide)
  have twelve := MatchedWheelOddBudget.source_twelve source spherical fiveSix
  rw [twelve,width] at paid
  change (NativeCoreParity.oddOutside S next).card + 6 ≤
    12 + (MatchedWheelOddBudget.frees P).card at paid
  have sharedFree : (MatchedWheelOddBudget.frees P).card ≤ 3 := freeBound
  have odd : (NativeCoreParity.oddOutside S next).card ≤ 12 := by omega
  have nextAway := MatchedWheelNativeFrame.away source tri P N point spherical boundary
    next coreLabel
  have smallColour : (rotationPrimalGraph S).Colorable 4 := by
    rcases NativeSimpleNormalization.normalize S next geometry' frame.1 frame.2.1 odd low nextAway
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
end FourColor.NativeTightSixContinuation
