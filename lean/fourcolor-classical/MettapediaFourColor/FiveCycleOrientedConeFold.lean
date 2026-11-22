import MettapediaFourColor.FiveCycleConeFoldContinuation
import MettapediaFourColor.NativeLowDegreeOddBudget

/-!
# Either adjacent low port can drive the pentagonal cone fold

The opposite port is fixed by the actual chordless boundary. Together
the two merged ports cover the boundary, so every vertex remote from the
new core has an unchanged interior degree. The argument works in either
boundary orientation and reconstructs the complete cone colouring.
-/
namespace FourColor.FiveCycleOrientedConeFold

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FiveCycleNativeDisk.cut C))

local notation "S" => FiveCycleNativeDisk.raw rotation C side cut
local notation "H" => FiveCycleNativeCone.graph rotation C side cut
local notation "R" =>
  SimpleGraphDartRotation.Data.toRotationSystem
    (FiveCycleNativeCone.graph rotation C side cut)
    (FiveCycleNativeCone.data rotation sphere C side cut)
local notation "p" => FiveCycleNativeCone.port rotation C side cut

local instance : Fintype (NativeDiskCone.Vertex (S)) := FinsetCoe.fintype _

private theorem boundary_pair (j : Fin 5) (atEnd : j = 1 ∨ j = 4) :
    (cycleGraph 5).Adj j 0 ∧ (cycleGraph 5).Adj j (j+j) ∧
      (0 : Fin 5) ≠ j+j ∧ ¬ (cycleGraph 5).Adj 0 (j+j) ∧
      ∀ i, i = 0 ∨ i = j+j ∨ (cycleGraph 5).Adj 0 i ∨ (cycleGraph 5).Adj (j+j) i := by
  rcases atEnd with rfl | rfl <;> decide +kernel

include sphere in
theorem colourable (j : Fin 5) (atEnd : j = 1 ∨ j = 4)
    (four : (H).degree (p j) = 4) (coreUpper : (H).degree (p 0) ≤ 8)
    (lower : ∀ v, 5 ≤ G.degree v) (upper : ∀ v, v ≠ C 0 → G.degree v ≤ 6)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F)
    (size : Nat.card (H).Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) :
    (H).Colorable 4 := by
  obtain ⟨first,second,different,nonedge,cover⟩ := boundary_pair j atEnd
  have readAdj := FiveCycleNativeCone.port_adjacency rotation sphere C side cut
  let d : (R).D := ⟨(p j,p 0),(readAdj _ _).mpr first⟩
  have atLow : degree (R) ((R).vertOf d) = 4 := by
    change degree (R) (p j) = 4
    rwa [EulerianSimpleColouring.degree]
  have geometry := FiveCycleFanFillings.geometry rotation sphere C side cut
  have atCore : EulerianFourStar.neighbour (R) d 0 = p 0 := rfl
  have separate : p 0 ≠ p (j+j) :=
    fun equal => different (FiveCycleNativeCone.port_injective rotation C side cut equal)
  have absent : ¬ (rotationPrimalGraph (R)).Adj (p 0) (p (j+j)) := by
    rw [EulerianSimpleColouring.primal,readAdj]
    exact nonedge
  have attached : (rotationPrimalGraph (R)).Adj ((R).vertOf d) (p (j+j)) := by
    change (rotationPrimalGraph (R)).Adj (p j) (p (j+j))
    rw [EulerianSimpleColouring.primal]
    exact (readAdj _ _).mpr second
  have opposite : EulerianFourStar.neighbour (R) d 2 = p (j+j) := by
    exact FourStarOppositeNonedge.opposite (R) d geometry atLow (p (j+j)) attached
      (by simpa only [atCore] using separate)
      (by simpa only [atCore] using absent)
  have legal : EulerianFourStar.LegalPair (R) d := by
    constructor
    · rwa [atCore,opposite]
    · rwa [atCore,opposite]
  have higher (v) (away : v ≠ p 0) : degree (R) v ≤ 6 := by
    rw [EulerianSimpleColouring.degree]
    exact FiveCycleConeDegree.off_core_upper rotation sphere C side cut (C 0) rfl upper v away
  have covered (v) (zero : v ≠ p 0) (opp : v ≠ p (j+j))
      (notZero : ¬ (rotationPrimalGraph (R)).Adj (p 0) v)
      (notOpp : ¬ (rotationPrimalGraph (R)).Adj (p (j+j)) v) : 5 ≤ degree (R) v := by
    rcases NativeDiskCone.exhaustive (S) v with ⟨w,rfl⟩ | rfl
    · by_cases boundary : w.val ∈ InducedFiveCycleShores.vertices C
      · obtain ⟨i,_,same⟩ := Finset.mem_image.mp boundary
        have vAt : p i = NativeDiskCone.old (S) w :=
          congrArg (NativeDiskCone.old (S))
            (show FiveCycleNativePorts.port rotation C side cut i = w from Subtype.ext same)
        rcases cover i with eq | eq | edge | edge
        · exact (zero (vAt.symm.trans (congrArg p eq))).elim
        · exact (opp (vAt.symm.trans (congrArg p eq))).elim
        · exfalso
          apply notZero
          rw [← vAt,EulerianSimpleColouring.primal]
          exact (readAdj _ _).mpr edge
        · exfalso
          apply notOpp
          rw [← vAt,EulerianSimpleColouring.primal]
          exact (readAdj _ _).mpr edge
      · rw [EulerianSimpleColouring.degree,
          FiveCycleConeDegree.interior_degree rotation sphere C side cut w boundary]
        exact lower w.val
    · rw [EulerianSimpleColouring.degree,FiveCycleNativeCone.apex_degree rotation sphere C side cut]
  have odd := NativeLowDegreeOddBudget.one (R) geometry (p 0) (p j) higher
    ((readAdj _ _).mpr first).ne (by rw [EulerianSimpleColouring.degree,four])
  have bound : degree (R) (p 0) ≤ 8 := by rwa [EulerianSimpleColouring.degree]
  have result := NativeCoveredFourContinuation.colourable (R) d geometry atLow
    (fun v => (by decide : 3 ≤ 4).trans
      (by rw [EulerianSimpleColouring.degree]
          exact FiveCycleConeDegree.minimum rotation sphere C side cut lower v))
    legal (by simpa only [atCore] using higher)
    (by simpa only [atCore,opposite] using covered)
    (by rw [atCore]; omega)
    parent size smaller
  rwa [EulerianSimpleColouring.primal] at result

end
end FourColor.FiveCycleOrientedConeFold
