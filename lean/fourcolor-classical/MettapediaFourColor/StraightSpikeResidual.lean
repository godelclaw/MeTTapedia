import MettapediaFourColor.StraightSpikeGain

/-!
# A branch near the end of a triple or many contacts with sixes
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

open Surround Port.Wheel

theorem persist_of_spikes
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
      (let K := dual D sph
       let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
       ¬ Plate.Supplies S ∧
       (Hinge.Branch.RegularAtTriangles K →
         Hinge.Branch.Clear S ∧
           120 + 6 * Hinge.Branch.Wide.surplus K ≤ Hinge.Branch.Wide.exposure K ∧
           30 ≤ Hinge.Branch.Wide.contacts K)) →
      (let K := dual D sph
       let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
       Hinge.Branch.Clear S ∧ 120 ≤ Hinge.Branch.Border.risk K ∧
         20 ≤ Hinge.Branch.Border.incidences K) →
      (let K := dual D sph
       let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
       120 + 5 * (Hinge.Branch.Relief.longRims K : ℤ) ≤ Hinge.Branch.Relief.leftOver S ∧
         24 + 2 * (Hinge.Branch.Relief.sevens K).card +
           Hinge.Branch.Relief.longRims K ≤ Hinge.Branch.Relief.meet K) →
      (let K := dual D sph
       120 + 5 * Hinge.Branch.Relief.longRims K ≤
         6 * Hinge.Branch.Wide.contacts K + Hinge.Branch.Mix.loss K ∧
       120 + 5 * Hinge.Branch.Relief.longRims K ≤ 6 * Hinge.Branch.Mix.contacts K ∧
       20 ≤ Hinge.Branch.Wide.contacts K + (Hinge.Branch.Mix.junctions K).card) →
      (let K := dual D sph
       48 + 2 * Hinge.Branch.Relief.longRims K ≤
         2 * Hinge.Branch.Wide.contacts K + (Hinge.Branch.Axis.bad K).card) →
      ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q) :
    PersistRemaining := by
  apply persist_of_mix
  intro V _ _ G _ D sph six size g all supply one three joint ten loads cuts points
    old high wide border relief mix r U state
  by_contra fail
  have bad : ¬TaitColorable G := fun win => fail (gain_of_tait g state.narrow win)
  have count := axis_constraint D sph g six (erase_single D sph g all) bad
  exact fail (solve G D sph six size g all supply one three joint ten loads cuts points
    old high wide border relief mix count r U state)

end
end Sphere
end FourColor.Augment.Local.Straight
