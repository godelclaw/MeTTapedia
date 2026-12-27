import MettapediaFourColor.LocalPortFloodChoose

/-!
# A stronger necessary condition on the five-six residual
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

def Dense :=
  Residue D ∧ ((∀ i, ShortFaces.size D.toRotationSystem i ≤ 6) →
    ∀ p, Isolated (dual D sph) p → ¬FreeCorner (dual D sph) p ∧ Crowded (dual D sph) p)

include g six in
theorem dense_of_no_gain {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (no : ¬∃ q, Better G r q) : Dense D sph := by
  refine ⟨necessary D sph g six state no,?_⟩
  intro low p iso
  have off : ¬FreeCorner (dual D sph) p :=
    fun e => no (gain_of_tait g state (free_colour D sph g six low iso e))
  exact ⟨off,crowded (geometry D sph (unique_edges D sph g six.1) g six) iso off⟩

/-- The unsolved input. Larger faces are still unrestricted. -/
def DenseRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (data : Data H) (sphere : BridgelessSphericalCubicMapData data.toRotationSystem),
    CubicDualInternallySixConnected H → 20 ≤ Fintype.card W → Geometry H →
    (∀ i j, H.Adj i j → ∃ f, FourColor.Augment.Local.Single H i j f) → Dense data sphere →
    ∀ r U, Residual H (FourColor.Augment.Local.around data) r U → ∃ q, Better H r q

theorem dense_sufficient (rest : DenseRemaining) : ResidualGain := by
  intro W _ _ H _ data sphere internal count geom all r U state
  by_contra no
  exact no (rest H data sphere internal count geom all
    (dense_of_no_gain data sphere geom internal state.narrow no) r U state)

end Flood

end
end FourColor.Augment.Local.Port.Height
