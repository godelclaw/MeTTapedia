import MettapediaFourColor.LocalPortFloodAway

/-!
# Reduction of the remaining five-six case to maps made entirely of clustered pentagons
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


def TripleCover : Prop :=
  (∀ i, ShortFaces.size D.toRotationSystem i ≤ 6) →
    (∀ p, ShortFaces.size D.toRotationSystem p = 5 → AtTriple D p) ∧ ∀ e : G.Dart, ¬Run D 3 e

include sph g six in
theorem triple_cover {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (no : ¬∃ q, Better G r q) : TripleCover D := by
  intro low
  refine ⟨?_,(necessary D sph g six state no low).2⟩
  intro p five
  by_contra miss
  exact no (away_gain D sph g six low five miss state)

/-- The remaining gain problem still includes all maps with larger faces. -/
def TripleRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (data : Data H), BridgelessSphericalCubicMapData data.toRotationSystem →
    CubicDualInternallySixConnected H → 20 ≤ Fintype.card W → Geometry H →
    (∀ i j, H.Adj i j → ∃ f, FourColor.Augment.Local.Single H i j f) → TripleCover data →
    ∀ r U, Residual H (FourColor.Augment.Local.around data) r U → ∃ q, Better H r q

theorem triple_sufficient (rest : TripleRemaining) : ResidualGain := by
  intro W _ _ H _ data sphere internal count geom all r U state
  by_contra no
  exact no (rest H data sphere internal count geom all
    (triple_cover data sphere geom internal state.narrow no) r U state)

end Flood

end
end FourColor.Augment.Local.Port.Height
