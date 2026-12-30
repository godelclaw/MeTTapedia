import MettapediaFourColor.StraightHexBranches

/-!
# The remaining supply problem permits branching overlaps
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
attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open Surround

open HexTurn

/-- Open. The sets may overlap at vertices of arbitrary degree. Only
two local patterns at large overlaps are excluded. -/
def JointSupply : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
    let K := dual D sph
    let B := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
    Toll.Contacts K → Toll.NoDiamond B →
    (∀ ⦃x y⦄, K.Adj x y → MissEdge K x y) → (∀ x, ¬Plate.Twins K x) → JointHits B

/-- Reconstruction alone restores a disjoint cover. This direction
does not invoke minimality or any source of edge colourings. -/
theorem joint_iff : JointSupply ↔ TransversalSupply := by
  constructor
  · intro h _ _ _ G _ D sph six size g _ _ contacts diamond omitEdge no
    have j := h G D sph six size g contacts diamond omitEdge no
    have geo := geometry D sph (unique_edges D sph g six.1) g six
    obtain ⟨_,f⟩ := j.complete geo (pentagon_cuts D sph g six) no
    exact f.twoHits
  intro h _ _ _ G _ D sph six size g _ _ contacts diamond omitEdge no
  exact (h G D sph six size g contacts diamond omitEdge no).joint _

theorem touching_of_joint (h : JointSupply) : TouchingRemaining := by
  intro V _ _ G _ D sph six size g all _ _ _ _ contacts diamond s U state
  by_contra fail
  obtain ⟨single,nopair,_⟩ := obstruction_at_fives D sph g six state.narrow all fail
  exact fail (joint_gain D sph g six state.narrow all
    (h G D sph six size g contacts diamond single nopair))

theorem persist_of_joint (h : JointSupply) : PersistRemaining :=
  persist_of_touching (touching_of_joint h)

theorem onePair_of_joint (h : JointSupply) : OnePair :=
  onePair_of_persistence (persist_of_joint h)

theorem fourColor_of_joint (h : JointSupply) : FourColorTheorem :=
  fourColor_of_touching (touching_of_joint h)

theorem drawing_of_joint (h : JointSupply) {W : Type*} [Finite W]
    {H : SimpleGraph W} (d : PlaneDrawing H) : H.Colorable 4 :=
  drawing_of_touching (touching_of_joint h) d

end
end Sphere
end FourColor.Augment.Local.Straight
