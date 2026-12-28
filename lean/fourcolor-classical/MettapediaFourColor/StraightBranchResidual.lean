import MettapediaFourColor.StraightBranchGain

/-!
# The remaining pentagon must see a six or a vertex of degree at least eight
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood Port.Wheel.Parallel
open Port.Wheel.Parallel.Junction

attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open Surround

theorem persist_of_branches
    (solve : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
      (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
      (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
      ContourSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) →
      LockedMarks D sph → LockedTriples D sph → Persistent D sph →
      10 ≤ (LargeFaces (dual D sph)).card →
      Loads (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) (mass (dual D sph)) →
      (let K := dual D sph
       let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
       (∀ h, ¬Junction.Opening S h) ∧
       Junction.unpaid S = 48 + Junction.spare S + Junction.excess S ∧
       36 + 2 * (∑ h ∈ LargeFaces K, (K.degree h - 9)) ≤ 3 * (Junction.other S).card) →
      (let K := dual D sph
       let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
       ¬ Junction.Opportunity S ∧
       36 + 2 * (∑ h ∈ LargeFaces K, (K.degree h - 9)) ≤ 3 * (Junction.outstanding S).card) →
      (let K := dual D sph
       let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
       Hinge.Still S ∧ 120 + Hinge.margin K ≤ Hinge.shortage K ∧
         Hinge.shortage K ≤ Hinge.outside K + 6 * (Hinge.centres K).card) →
      (let K := dual D sph
       ∃ p v, K.degree p = 5 ∧ K.Adj p v ∧ (K.degree v = 6 ∨ 8 ≤ K.degree v)) →
      ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q) :
    PersistRemaining := by
  apply persist_of_hinges
  intro V _ _ G _ D sph six size g all supply one three joint ten loads cuts points old r U state
  by_contra fail
  apply fail
  refine solve G D sph six size g all supply one three joint ten loads cuts points old ?_ r U state
  by_contra missing
  have high := geometry D sph (unique_edges D sph g six.1) g six
  have clean : Hinge.Branch.RegularAtFives (dual D sph) := by
    intro p dp v pv
    have low : 5 ≤ (dual D sph).degree v := high.minimum_degree v
    have n : ¬ ((dual D sph).degree v = 6 ∨ 8 ≤ (dual D sph).degree v) :=
      fun dis => missing ⟨p, v, dp, pv, dis⟩
    omega
  exact fail (branch_gain D sph g six all state.narrow clean)

end
end Sphere
end FourColor.Augment.Local.Straight
