import MettapediaFourColor.LocalWheelOpenBoundary
import MettapediaFourColor.MatchedWheelOddPetals
import MettapediaFourColor.MatchedWheelOffCoreFrame
import MettapediaFourColor.MatchedWheelFreeIncidence
import MettapediaFourColor.NativeSimpleNormalization
import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# Mixed matched wheels preserve the twelve-odd continuation budget

Every designated pentagon pair removes two odd petals. Actual owned
boundary positions charge at most one parity overlap per pair. Together
these pay for the additional odd vertices created by joint ear deletion.
The source geometry supplies the connected boundary, the quotient is
planar and strictly smaller, and a complete witness reconstructs all
vertices. The strict native induction hypothesis remains explicit.
-/
namespace FourColor.LocalMatchedWheelContinuation
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) {n : ℕ} (d : G.Dart)
  (geometry : LocalWheelDomain.Data rotation d.fst)
  (arity : G.degree d.fst = n + 5) (pairs : Finset (EvenWheelBoundaryReading.Index n))
  (profile : ∀ i : EvenWheelBoundaryReading.Index n,
    G.degree (EvenWheelAttachmentReading.petal rotation d i) =
      if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)
  (even : Even (n + 5)) (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

local notation "P" =>
  LocalMatchedWheel.occurrence rotation d geometry arity pairs profile even disjoint
local notation "tri" => geometry.triangular

include geometry arity profile even disjoint sphere degrees in
theorem supplied
    (sourceOdd : (MatchedWheelOddBudget.originalOdd (G := G)).card ≤ 12 + pairs.card)
    (smaller : NativeTwoSeamContinuation.Smaller rotation.toRotationSystem) : G.Colorable 4 := by
  have boundary : (G.induce
      (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected :=
    LocalWheelOpenBoundary.occurrence_boundary rotation d geometry arity pairs profile even disjoint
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
  have petalLabel : CoreWheelRemote.quotient P ((P).petal 0) =
      CoreWheelRemote.quotient P (P).hub := JointWheelQuotient.quotient_petal
        (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () 0
  have portEdge : (CoreWheelRemote.graph P).Adj (CoreWheelRemote.quotient P ((P).free 0))
      (CoreWheelRemote.quotient P (P).hub) := by
    have edge := SimpleGraph.map_adj_apply' (f := CoreWheelRemote.quotient P)
      ((P).free_adj 0).symm (fun same => portAway (same.trans petalLabel))
    change (G.map (CoreWheelRemote.quotient P)).Adj _ _
    rw [← petalLabel]
    exact edge
  obtain ⟨point,atFree,atCore⟩ := (N.edges _ _).mp portEdge
  let S := NativeTriangularRealization.rotation N.toForm point
  let core := S.vertOf (S.alpha point)
  have nativeGeometry := NativeTriangularRealization.geometry N.toForm point
  have coreLabel : MatchedWheelNativeFrame.labels rotation tri P N sphere boundary core =
      CoreWheelRemote.quotient P (P).hub := atCore
  have upper := MatchedWheelOffCoreFrame.upper rotation tri P N point sphere boundary
    core coreLabel (fun v different => by rcases degrees v different with h | h <;> omega)
  have remote := MatchedWheelOffCoreFrame.remote_minimum rotation tri P N point sphere boundary
    core coreLabel (fun v different => by rcases degrees v different with h | h <;> omega)
  have lowDegree := MatchedWheelFreeIncidence.native_low rotation tri P N sphere boundary
    point point 0 atFree (by
      rcases degrees ((P).free 0) ((P).free_ne_hub 0) with h | h <;> omega)
  have low : ∃ v, (rotationPrimalGraph S).Adj core v ∧ degree S v ≤ 4 :=
    ⟨S.vertOf point,(show (rotationPrimalGraph S).Adj (S.vertOf point) core from
      ⟨point,rfl,rfl⟩).symm,lowDegree⟩
  have paid := MatchedWheelCollisionBudget.joint_budget rotation tri P N sphere boundary
    point core coreLabel
  have removed := MatchedWheelOddPetals.cluster_credit rotation d geometry arity pairs
    profile disjoint even
  have cost := MatchedWheelOwnedFrees.collision_count rotation d geometry arity pairs
    profile disjoint even
  change (NativeCoreParity.oddOutside S core).card +
    (MatchedWheelCollisionBudget.clusterOdd P).card ≤
      (MatchedWheelOddBudget.originalOdd (G := G)).card +
        (MatchedWheelCollisionBudget.collisions rotation tri P).card at paid
  have odd : (NativeCoreParity.oddOutside S core).card ≤ 12 := by omega
  have away := MatchedWheelNativeFrame.away rotation tri P N point sphere boundary core coreLabel
  have strict : Nat.card S.D < Nat.card rotation.toRotationSystem.D :=
    MatchedWheelFacialNormalization.strict_darts rotation tri P N
  have colour : (rotationPrimalGraph S).Colorable 4 := by
    rcases NativeSimpleNormalization.normalize S core nativeGeometry upper remote odd low away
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
end FourColor.LocalMatchedWheelContinuation
