import MettapediaFourColor.LocalPortFloodPerimeterLimit

/-!
# Remaining large faces must cluster or have a bounded total perimeter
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

def PressureCase {V : Type} [Fintype V] (H : SimpleGraph V) [H.LocallyFinite] :=
  LargePair H 5 ∨
    (5 ≤ (LargeFaces H).card ∧ (Directions H).card + 24 ≤ 12 * (LargeFaces H).card ∧
      BeyondTwo H = Fives H)

def PressureRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (data : Data H) (sphere : BridgelessSphericalCubicMapData data.toRotationSystem),
    CubicDualInternallySixConnected H → 20 ≤ Fintype.card W → Geometry H →
    (∀ i j, H.Adj i j → ∃ f, FourColor.Augment.Local.Single H i j f) →
    PressureCase (dual data sphere) →
    ∀ r U, Residual H (FourColor.Augment.Local.around data) r U → ∃ q, Better H r q

theorem pressure_case_iff : ResidualGain ↔ PressureRemaining := by
  constructor
  · intro gain W _ _ H _ data sphere internal count geom all _ r U state
    exact gain H data sphere internal count geom all r U state
  intro rest W _ _ H _ data sphere internal count geom all r U state
  by_cases col : TaitColorable H
  · exact gain_of_tait geom state.narrow col
  apply rest H data sphere internal count geom all _ r U state
  by_cases near : LargePair (dual data sphere) 5
  · exact .inl near
  exact .inr ⟨Nat.lt_of_not_ge (fun h => col (separated_four data sphere geom internal near h)),
    perimeter_limit data sphere geom internal near col,
    distant_all data sphere geom internal near col⟩

theorem onePair_of_pressure_case (h : PressureRemaining) : OnePair :=
  onePair_of_residual (pressure_case_iff.mpr h)

end Flood

end
end FourColor.Augment.Local.Port.Height
