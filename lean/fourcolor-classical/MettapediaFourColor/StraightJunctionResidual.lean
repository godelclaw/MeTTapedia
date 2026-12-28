import MettapediaFourColor.StraightJunctionGain

/-!
# Applying the junction bound to the persistence problem

All the charges, and all the opening counts, refer to one and the
same dual. The degree bound needs no choice of an exterior class.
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

theorem persist_of_junctions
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
      ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q) :
    PersistRemaining := by
  apply persist_of_loads
  intro V _ _ G _ D sph six size g all supply one three joint ten loads r U state
  by_contra fail
  have no : ¬TaitColorable G := fun t => fail (gain_of_tait g state.narrow t)
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have quiet : ∀ h, ¬Junction.Opening (Port.Height.Flood.turn D sph shared) h :=
    fun _ hit => no (junction_tait D sph shared g ok (erase_single D sph g all) hit)
  have euler := direction_balance D sph g six
  exact fail (solve G D sph six size g all supply one three joint ten loads
    ⟨quiet, Junction.balance ok euler quiet, Junction.degree_bound ok euler quiet⟩ r U state)

end
end Sphere
end FourColor.Augment.Local.Straight
