import MettapediaFourColor.FiveRimLowOuterBoundary
import MettapediaFourColor.EvenCoreOddBudget
import MettapediaFourColor.MatchedWheelAbsorbedRemote
import MettapediaFourColor.MatchedWheelOffCoreFrame
import MettapediaFourColor.MatchedWheelFreeIncidence
import MettapediaFourColor.NativeSimpleNormalization
import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# The low outer four-star is absorbed by a strict matched-wheel continuation

At every even width six through twelve, the selected hat parity includes
the unique low outer vertex. The actual quotient has a connected open
boundary and a spherical native normalization. Its remote vertices come
from outside the whole contracted cluster, where the source lower bound
is five. Euler and the shared free attachments pay at most twelve odd
vertices. Complete colourings reconstruct the entire source graph.
The strict parent induction remains an explicit hypothesis.
-/
namespace FourColor.FiveRimLowOuterContinuation
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 6) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 6), G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (chordless : ∀ i j : Fin (2 * m + 6),
    G.Adj (PuncturedStarReturns.rim rotation d i) (PuncturedStarReturns.rim rotation d j) →
      j = i - 1 ∨ j = i + 1)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (minimum : ∀ v, v ≠ d.fst → 4 ≤ G.degree v)
  (upper : ∀ v, v ≠ d.fst → G.degree v ≤ 6)
  (exception : G.degree (FiveRimAnnulus.boundary rotation d cyclic arity tri 0) = 4)
  (ordinary : ∀ i : Fin (2 * m + 6), i ≠ 0 →
    5 ≤ G.degree (FiveRimAnnulus.boundary rotation d cyclic arity tri i))
  (outsideLower : ∀ v, v ≠ d.fst →
    v ≠ FiveRimAnnulus.boundary rotation d cyclic arity tri 0 → 5 ≤ G.degree v)

include cyclic arity tri five chordless sphere minimum upper exception ordinary outsideLower in
theorem colourable (few : m ≤ 3)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F)
    (parentSize : Nat.card G.Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) : G.Colorable 4 := by
  let P := FiveRimLowOuterWheel.occurrence rotation d cyclic arity tri five
      chordless sphere minimum upper exception ordinary
  have boundary : (G.induce
      (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected :=
    FiveRimLowOuterBoundary.connected rotation d cyclic arity tri five
        chordless sphere minimum upper exception ordinary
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
  have nativeUpper := MatchedWheelOffCoreFrame.upper rotation tri P N point sphere boundary
    core coreLabel upper
  have remote := MatchedWheelAbsorbedRemote.native_minimum P rotation tri N point sphere boundary
    core coreLabel (fun v outside => by
      apply outsideLower
      · intro same
        exact outside (same ▸ P.hub_mem_cluster)
      · intro same
        have selectedZero : (0 : Fin (2 * m + 6)) ∈ EvenWheelAlternatingPorts.selected m := by
          simp only [EvenWheelAlternatingPorts.selected,Finset.mem_filter,Finset.mem_univ,
            true_and,Fin.val_zero,Nat.zero_mod]
        have chosen : FiveRimAnnulus.boundary rotation d cyclic arity tri 0 ∈ P.hats :=
          ⟨0,selectedZero,rfl⟩
        exact outside (same ▸ P.hat_mem_cluster chosen))
  have lowDegree := MatchedWheelFreeIncidence.native_low rotation tri P N sphere boundary
    point point 0 atFree (upper (P.free 0) (P.free_ne_hub 0))
  have low : ∃ v, (rotationPrimalGraph S).Adj core v ∧ degree S v ≤ 4 :=
    ⟨S.vertOf point,(show (rotationPrimalGraph S).Adj (S.vertOf point) core from
      ⟨point,rfl,rfl⟩).symm,lowDegree⟩
  have paid := MatchedWheelOddBudget.joint_budget rotation tri P N sphere boundary point core
    coreLabel (fun i => by
      have h : G.degree (P.petal i) = 5 := five i
      rw [h]
      decide)
  have sourceCount := EvenCoreOddBudget.supplied rotation d.fst sphere arity upper
  change (NativeCoreParity.oddOutside S core).card + (2 * m + 6) ≤
    (MatchedWheelOddBudget.originalOdd (G := G)).card + (MatchedWheelOddBudget.frees P).card
      at paid
  have freeBound : (MatchedWheelOddBudget.frees P).card ≤ m + 3 :=
    FiveRimLowOuterWheel.free_card rotation d cyclic arity tri five
        chordless sphere minimum upper exception ordinary
  have odd : (NativeCoreParity.oddOutside S core).card ≤ 12 := by omega
  have away := MatchedWheelNativeFrame.away rotation tri P N point sphere boundary core coreLabel
  have strict : Nat.card S.D < Nat.card G.Dart :=
    MatchedWheelFacialNormalization.strict_darts rotation tri P N
  have colour : (rotationPrimalGraph S).Colorable 4 := by
    rcases NativeSimpleNormalization.normalize S core geometry nativeUpper remote odd low away
        with solved | normalized
    · exact solved
    · obtain ⟨B,_⟩ := normalized
      have size : Nat.card B.map.D ≤ Nat.card S.D := by
        simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le S B
      have smallerColour := smaller B.map B.core B.geometry B.minimum B.upper B.remote B.odd B.low
        ((size.trans_lt strict).trans_le parentSize)
      obtain ⟨full,_⟩ := B.reconstruct smallerColour.some
      exact ⟨full⟩
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  let oldColour := (rotationPrimalGraph S).recolorOfEmbedding e.symm.toEmbedding colour.some
  have proper := NativeTriangularRealization.graph_colouring N.toForm point oldColour
  obtain ⟨_,full,_,_⟩ := MatchedWheelFacialNormalization.reconstruct
    rotation tri P sphere boundary N _ proper
  exact ⟨G.recolorOfEmbedding e.toEmbedding full⟩

end
end FourColor.FiveRimLowOuterContinuation
