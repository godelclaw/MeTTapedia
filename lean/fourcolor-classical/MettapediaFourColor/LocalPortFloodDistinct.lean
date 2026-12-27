import MettapediaFourColor.LocalPortFloodThree

/-!
# Localizing the remaining five-six case at three separate contacts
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


def SeparateContacts :=
  Dense D sph ∧ ((∀ i, ShortFaces.size D.toRotationSystem i ≤ 6) →
    ∀ p, Isolated (dual D sph) p → ¬Paired (dual D sph) p ∧ TripleTwo (dual D sph) p)

include g six in
theorem separate_of_no_gain {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (no : ¬∃ q, Better G r q) : SeparateContacts D sph := by
  have dense := dense_of_no_gain D sph g six state no
  refine ⟨dense,?_⟩
  intro low p iso
  have off : ¬Paired (dual D sph) p := fun e => no (paired_gain D sph g six low iso e state)
  exact ⟨off,triple_two (geometry D sph (unique_edges D sph g six.1) g six)
    iso (dense.2 low p iso).1 off⟩

/-- All larger faces are still allowed. -/
def SeparateRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (data : Data H) (sphere : BridgelessSphericalCubicMapData data.toRotationSystem),
    CubicDualInternallySixConnected H → 20 ≤ Fintype.card W → Geometry H →
    (∀ i j, H.Adj i j → ∃ f, FourColor.Augment.Local.Single H i j f) →
    SeparateContacts data sphere →
    ∀ r U, Residual H (FourColor.Augment.Local.around data) r U → ∃ q, Better H r q

theorem separate_sufficient (rest : SeparateRemaining) : ResidualGain := by
  intro W _ _ H _ data sphere internal count geom all r U state
  by_contra no
  exact no (rest H data sphere internal count geom all
    (separate_of_no_gain data sphere geom internal state.narrow no) r U state)

end Flood

end
end FourColor.Augment.Local.Port.Height
