import MettapediaFourColor.LocalPortFloodStraightPaint

/-!
# Separated large faces force a Tait colouring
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


variable (fields : WheelFields (dual D sph))


include g six in
theorem separated_large_colour (none : ¬LargePair (dual D sph) 5) : TaitColorable G := by
  by_cases pair : TwoLarge D sph
  · obtain ⟨v,_,_,high,_⟩ := pair
    have pos := enough_fives D sph g six v high
    obtain ⟨p,h⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) pos)
    exact separated_pentagon D sph g six none (Finset.mem_filter.mp h).2
  exact at_most_one_large D sph g six pair

/-- Only the case of two distinct large faces at distance at most five remains. -/
def ClusteredRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (data : Data H) (sphere : BridgelessSphericalCubicMapData data.toRotationSystem),
    CubicDualInternallySixConnected H → 20 ≤ Fintype.card W → Geometry H →
    (∀ i j, H.Adj i j → ∃ f, FourColor.Augment.Local.Single H i j f) →
    LargePair (dual data sphere) 5 →
    ∀ r U, Residual H (FourColor.Augment.Local.around data) r U → ∃ q, Better H r q

theorem clustered_iff : ResidualGain ↔ ClusteredRemaining := by
  constructor
  · intro gain W _ _ H _ data sphere internal count geom all _ r U state
    exact gain H data sphere internal count geom all r U state
  intro rest W _ _ H _ data sphere internal count geom all r U state
  by_cases col : TaitColorable H
  · exact gain_of_tait geom state.narrow col
  apply rest H data sphere internal count geom all _ r U state
  exact Classical.byContradiction fun none =>
    col (separated_large_colour data sphere geom internal none)

theorem onePair_of_clustered (h : ClusteredRemaining) : OnePair :=
  onePair_of_residual (clustered_iff.mpr h)

end Flood

end
end FourColor.Augment.Local.Port.Height
