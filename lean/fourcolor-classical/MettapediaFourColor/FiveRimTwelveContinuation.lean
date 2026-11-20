import MettapediaFourColor.FiveRimOpenBoundary
import MettapediaFourColor.FiveRimTwelveBudget
import MettapediaFourColor.MatchedWheelOffCoreFrame
import MettapediaFourColor.MatchedWheelFreeIncidence
import MettapediaFourColor.NativeSimpleNormalization
import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# The supplied twelve-wheel returns to strict native induction

The actual connected open boundary supplies planar facial normalization.
Only off-core source degree bounds are used. The original eighteen odd
vertices pay for twelve deleted odd petals and at most six shared free
vertices. Cleanup returns a strictly smaller admitted native map, whose
one complete colouring reconstructs the entire source.
The explicit strict induction hypothesis is not discharged here.
-/
namespace FourColor.FiveRimTwelveContinuation
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 12) (tri : Triangular rotation)
  (five : ∀ i : Fin 12, G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (minimum : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

include cyclic arity tri five sphere minimum degrees in
theorem supplied (smaller : NativeTwoSeamContinuation.Smaller rotation.toRotationSystem) :
    G.Colorable 4 := by
  let P := FiveRimTwelveWheel.occurrence rotation d cyclic arity tri five sphere minimum degrees
  have boundary : (G.induce
      (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected :=
    FiveRimOpenBoundary.connected rotation d cyclic arity tri five sphere minimum degrees
  rcases MatchedWheelFacialNormalization.supplied rotation tri P sphere boundary with solved | next
  · obtain ⟨C⟩ := solved
    let full := JointWheelReconstruction.reconstruct (CoreWheelRemote.family P)
      (CoreWheelRemote.separated P) C
    exact ⟨G.recolorOfEmbedding
      (Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)).toEmbedding full⟩
  obtain ⟨N⟩ := next
  let : Finite N.Dart := N.finite
  let : Fintype N.Dart := Fintype.ofFinite _
  let : DecidableEq N.Dart := N.decEq
  have portAway := JointWheelQuotient.quotient_free_ne_hub
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () 0
  have petalLabel : CoreWheelRemote.quotient P (P.petal 0) =
      CoreWheelRemote.quotient P P.hub := JointWheelQuotient.quotient_petal
        (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () 0
  have portEdge : (CoreWheelRemote.graph P).Adj (CoreWheelRemote.quotient P (P.free 0))
      (CoreWheelRemote.quotient P P.hub) := by
    have edge := SimpleGraph.map_adj_apply' (f := CoreWheelRemote.quotient P)
      (P.free_adj 0).symm (fun same => portAway (same.trans petalLabel))
    change (G.map (CoreWheelRemote.quotient P)).Adj _ _
    rw [← petalLabel]
    exact edge
  obtain ⟨point,atFree,atCore⟩ := (N.edges _ _).mp portEdge
  let S := NativeTriangularRealization.rotation N.toForm point
  let core := S.vertOf (S.alpha point)
  have geometry := NativeTriangularRealization.geometry N.toForm point
  have coreLabel : MatchedWheelNativeFrame.labels rotation tri P N sphere boundary core =
      CoreWheelRemote.quotient P P.hub := atCore
  have upper := MatchedWheelOffCoreFrame.upper rotation tri P N point sphere boundary
    core coreLabel (fun v different => by rcases degrees v different with h | h <;> omega)
  have remote := MatchedWheelOffCoreFrame.remote_minimum rotation tri P N point sphere boundary
    core coreLabel (fun v different => by rcases degrees v different with h | h <;> omega)
  have lowDegree := MatchedWheelFreeIncidence.native_low rotation tri P N sphere boundary
    point point 0 atFree (by
      rcases degrees (P.free 0) (P.free_ne_hub 0) with h | h <;> omega)
  have low : ∃ v, (rotationPrimalGraph S).Adj core v ∧ degree S v ≤ 4 :=
    ⟨S.vertOf point,(show (rotationPrimalGraph S).Adj (S.vertOf point) core from
      ⟨point,rfl,rfl⟩).symm,lowDegree⟩
  have paid := MatchedWheelOddBudget.joint_budget rotation tri P N sphere boundary point core
    coreLabel (fun i => by
      have h : G.degree (P.petal i) = 5 := five i
      rw [h]
      decide)
  have eighteen := FiveRimTwelveBudget.source_eighteen rotation d sphere arity degrees
  rw [eighteen] at paid
  change (NativeCoreParity.oddOutside S core).card + 12 ≤
    18 + (MatchedWheelOddBudget.frees P).card at paid
  have freeBound : (MatchedWheelOddBudget.frees P).card ≤ 6 :=
    FiveRimTwelveWheel.free_card rotation d cyclic arity tri five sphere minimum degrees
  have odd : (NativeCoreParity.oddOutside S core).card ≤ 12 := by omega
  have away := MatchedWheelNativeFrame.away rotation tri P N point sphere boundary core coreLabel
  have strict : Nat.card S.D < Nat.card rotation.toRotationSystem.D :=
    MatchedWheelFacialNormalization.strict_darts rotation tri P N
  have colour : (rotationPrimalGraph S).Colorable 4 := by
    rcases NativeSimpleNormalization.normalize S core geometry upper remote odd low away
        with solved | normalized
    · exact solved
    · obtain ⟨B,_⟩ := normalized
      have size : Nat.card B.map.D ≤ Nat.card S.D := by
        simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le S B
      have smallerColour := smaller B.map B.core B.geometry B.minimum B.upper B.remote B.odd B.low
        (size.trans_lt strict)
      obtain ⟨full,_⟩ := B.reconstruct smallerColour.some
      exact ⟨full⟩
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  let oldColour := (rotationPrimalGraph S).recolorOfEmbedding e.symm.toEmbedding colour.some
  have proper := NativeTriangularRealization.graph_colouring N.toForm point oldColour
  obtain ⟨_,full,_,_⟩ := MatchedWheelFacialNormalization.reconstruct
    rotation tri P sphere boundary N _ proper
  exact ⟨G.recolorOfEmbedding e.toEmbedding full⟩

end
end FourColor.FiveRimTwelveContinuation
