import MettapediaFourColor.LocalPortFloodCluster

/-!
# Remove the separated and three-consecutive cases from the remaining obligation
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open EvenWheelBoundaryReading
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

attribute [local instance] perimeterNeighbours
open FourColor.Augment.Local.Port.Wheel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (six : CubicDualInternallySixConnected G)

/-- In a sphere with faces of size at most six, every pentagon that
touches a pentagon must lie at a triple. Exactly three consecutive
pentagonal neighbours are excluded as well. -/
def Residue : Prop :=
  (∀ i, ShortFaces.size D.toRotationSystem i ≤ 6) →
    Clustered D ∧ ∀ e : G.Dart, ¬Run D 3 e

include sph g six in
theorem necessary {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (no : ¬∃ q, Better G r q) : Residue D := by
  intro low
  refine ⟨clustered D sph g six low state no,?_⟩
  exact fun e h => no (run_gain D sph g six low (.inr h) state)

/-- The unsolved input. Larger faces are still unrestricted. -/
def Remaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (data : Data H), BridgelessSphericalCubicMapData data.toRotationSystem →
    CubicDualInternallySixConnected H → 20 ≤ Fintype.card W → Geometry H →
    (∀ i j, H.Adj i j → ∃ f, FourColor.Augment.Local.Single H i j f) → Residue data →
    ∀ r U, Residual H (FourColor.Augment.Local.around data) r U → ∃ q, Better H r q

theorem sufficient (rest : Remaining) : ResidualGain := by
  intro W _ _ H _ data sphere internal count geom all r U state
  by_contra no
  exact no (rest H data sphere internal count geom all
    (necessary data sphere geom internal state.narrow no) r U state)

end Flood

end
end FourColor.Augment.Local.Port.Height
