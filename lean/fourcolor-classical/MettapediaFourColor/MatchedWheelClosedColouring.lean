import MettapediaFourColor.MatchedWheelCollisionBudget
import MettapediaFourColor.MatchedWheelOffCoreFrame
import MettapediaFourColor.NativeSevenOddColouring

/-!
# A geometric matched-wheel budget supplies a complete original colouring

The source and its actual independent-hat occurrence supply the planar
quotient. Original odd vertices in the cluster pay for the two-sided
overlap costs. A seven-odd output is independently coloured by closed
actual-dart induction, then one complete witness reconstructs the wheel.
No smaller-map colouring hypothesis or completed theorem is an input.
-/
namespace FourColor.MatchedWheelClosedColouring

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap
open MatchedWheelOddBudget MatchedWheelCollisionBudget

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (tri : Triangular rotation) (P : MatchedWheelOccurrence.Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (boundary : (G.induce
    (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected)
  (degrees : ∀ v, v ≠ P.hub → G.degree v = 5 ∨ G.degree v = 6)

include sphere boundary degrees in
theorem colourable
    (paid : (originalOdd (G := G)).card + (collisions rotation tri P).card ≤
      (clusterOdd P).card + 7) : G.Colorable 4 := by
  rcases MatchedWheelFacialNormalization.supplied rotation tri P sphere boundary with solved | next
  · let full := JointWheelReconstruction.reconstruct (CoreWheelRemote.family P)
      (CoreWheelRemote.separated P) solved.some
    exact ⟨G.recolorOfEmbedding
      (Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)).toEmbedding full⟩
  obtain ⟨N⟩ := next
  let : Finite N.Dart := N.finite
  let : Fintype N.Dart := Fintype.ofFinite _
  let : DecidableEq N.Dart := N.decEq
  have freeAway := JointWheelQuotient.quotient_free_ne_hub
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () 0
  have petalLabel : CoreWheelRemote.quotient P (P.petal 0) =
      CoreWheelRemote.quotient P P.hub := JointWheelQuotient.quotient_petal
        (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () 0
  have freeEdge : (CoreWheelRemote.graph P).Adj (CoreWheelRemote.quotient P (P.free 0))
      (CoreWheelRemote.quotient P P.hub) := by
    have edge := SimpleGraph.map_adj_apply' (f := CoreWheelRemote.quotient P)
      (P.free_adj 0).symm (fun same => freeAway (same.trans petalLabel))
    change (G.map (CoreWheelRemote.quotient P)).Adj _ _
    rw [← petalLabel]
    exact edge
  obtain ⟨point,atFree,atCore⟩ := (N.edges _ _).mp freeEdge
  let S := NativeTriangularRealization.rotation N.toForm point
  let core := S.vertOf (S.alpha point)
  have geometry := NativeTriangularRealization.geometry N.toForm point
  have coreLabel : MatchedWheelNativeFrame.labels rotation tri P N sphere boundary core =
      CoreWheelRemote.quotient P P.hub := atCore
  have upper := MatchedWheelOffCoreFrame.upper rotation tri P N point sphere boundary
    core coreLabel (fun v different => by rcases degrees v different with h | h <;> omega)
  have remote := MatchedWheelOffCoreFrame.remote_minimum rotation tri P N point sphere boundary
    core coreLabel (fun v different => by rcases degrees v different with h | h <;> omega)
  have account := MatchedWheelCollisionBudget.joint_budget
    rotation tri P N sphere boundary point core coreLabel
  change (NativeCoreParity.oddOutside S core).card + (clusterOdd P).card ≤
    (originalOdd (G := G)).card + (collisions rotation tri P).card at account
  have odd : (NativeCoreParity.oddOutside S core).card ≤ 7 := by omega
  have colour := NativeSevenOdd.colourable S core geometry upper remote odd
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  let nativeColour := (rotationPrimalGraph S).recolorOfEmbedding e.symm.toEmbedding colour.some
  have proper := NativeTriangularRealization.graph_colouring N.toForm point nativeColour
  obtain ⟨_,full,_,_⟩ := MatchedWheelFacialNormalization.reconstruct
    rotation tri P sphere boundary N _ proper
  exact ⟨G.recolorOfEmbedding e.toEmbedding full⟩

include sphere boundary degrees in
theorem six_odd_hats (m : ℕ)
    (sourceOdd : (originalOdd (G := G)).card ≤ 12 + m)
    (removed : 2 * m + 6 ≤ (clusterOdd P).card)
    (shared : (collisions rotation tri P).card ≤ m) : G.Colorable 4 :=
  colourable rotation tri P sphere boundary degrees (by omega)

end
end FourColor.MatchedWheelClosedColouring
