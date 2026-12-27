import MettapediaFourColor.LocalPortFloodRestriction

/-!
# Two unrestricted large faces and the remaining geometric alternative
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

include g six in
theorem pair_colour {p : Face D} (five : ShortFaces.size D.toRotationSystem p = 5)
    (far : ¬NearLarge D sph p 4)
    (i j : Face D) (high : ∀ a, 7 ≤ ShortFaces.size D.toRotationSystem a → a = i ∨ a = j) :
    TaitColorable G := by
  apply distant_five D sph g six _ five ((no_large_iff D sph g six).mp far)
  left
  apply (loose_of_pair i j _).uncrowded
  intro a m
  exact high a (m.trans (dual_degree D sph (unique_edges D sph g six.1) a).le)

include g six in
theorem loose_contact {e : G.Dart} (five : ShortFaces.size D.toRotationSystem (left D e) = 5)
    (touch : ShortFaces.across D.toRotationSystem e = 5)
    (loose : Loose (dual D sph)) (far : ¬NearLarge D sph (left D e) 3) : TaitColorable G :=
  distant_touch D sph g six (.inl loose.uncrowded) five
    ((no_large_iff D sph g six).mp far) (e := e) rfl touch

include g six in
theorem large_contacts {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (no : ¬∃ q, Better G r q) : CrowdedHigh (dual D sph) ∨ CrownsClose D sph :=
  or_iff_not_imp_left.mpr fun h => close_crowns D sph g six (.inl h) state no

def CrowdedRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (data : Data H) (sphere : BridgelessSphericalCubicMapData data.toRotationSystem),
    CubicDualInternallySixConnected H → 20 ≤ Fintype.card W → Geometry H →
    (∀ i j, H.Adj i j → ∃ f, FourColor.Augment.Local.Single H i j f) →
    (CrowdedHigh (dual data sphere) ∨ CrownsClose data sphere) →
    ∀ r U, Residual H (FourColor.Augment.Local.around data) r U → ∃ q, Better H r q

theorem crowded_iff : ResidualGain ↔ CrowdedRemaining := by
  constructor
  · intro gain W _ _ H _ data sphere internal count geom all _ r U state
    exact gain H data sphere internal count geom all r U state
  intro rest W _ _ H _ data sphere internal count geom all r U state
  by_contra no
  apply no
  refine rest H data sphere internal count geom all ?_ r U state
  exact large_contacts data sphere geom internal state.narrow no

end Flood

end
end FourColor.Augment.Local.Port.Height
