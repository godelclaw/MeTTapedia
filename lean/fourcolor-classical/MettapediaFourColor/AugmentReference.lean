import MettapediaFourColor.AugmentFrontier
import MettapediaFourColor.LocalReference
import MettapediaFourColor.PlaneDrawing
import Mettapedia.GraphTheory.FourColor.GoertzelV24SimpleGraphTaitBridge
import Mettapedia.GraphTheory.FourColor.CubicDualInternalSixConnectivity
import FourColor.FourColorTheorem

/-!
# Where the partial matching argument must supply progress

The conditional endpoint reuses the map reduction of Gonthier and Werner
as ported by Chris Emery, along with the small cyclic-cut reductions.
The assumption about remaining matching states is open.
-/
namespace FourColor.Augment
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24SimpleGraphTaitBridge
open GoertzelV24FaceDualConnectedness ReferenceRotationRealization
open GoertzelV24SphericalMinimalCounterexampleSelection GoertzelV24StellarTaitReduction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

/-- Only geometric hypotheses on the input. No minimality, absence of
a colouring, or membership in a finite catalogue is assumed here. -/
def Remaining : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (data : Data G), BridgelessSphericalCubicMapData data.toRotationSystem →
    CubicDualInternallySixConnected G → 20 ≤ Fintype.card V →
    Selection G

theorem tait_of_remaining (h : Remaining) :
    EveryBridgelessSphericalCubicTaitColorable.{0} := by
  apply everyBridgelessSphericalCubicTaitColorable_of_no_minimal
  intro V _ _ G _ data small
  have internal := cubicDualInternallySixConnected_of_vertexMinimalTaitCounterexample data small
  exact graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable data small
    (from_cut (Local.geometry_of_minimal data small)
      (h G data small.toBridgelessSphericalCubicMapData internal (Local.twenty_of_minimal data small)))

theorem no_minimal (h : Remaining) {D : Type} [Finite D] (A : Hypermap D) :
    ¬ A.MinimalCounterExample := by
  classical
  intro small
  cases isEmpty_or_nonempty D with
  | inl empty =>
    exact small.noncolorable ⟨fun _ => 0, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | inr ne =>
    let := Fintype.ofFinite D
    let x := Classical.choice ne
    exact minimal_not_tait A x small (tait_of_remaining h _ (minimal_mapClass A x small))

theorem fourColor_of_remaining (h : Remaining) : FourColorTheorem :=
  fourColorTheorem_of_unavoidability (no_minimal h)

theorem drawing_of_remaining (h : Remaining) {V : Type*} [Finite V] {G : SimpleGraph V}
    (d : PlaneDrawing G) : G.Colorable 4 :=
  d.colorable (fourColor_of_remaining h)

end
end FourColor.Augment
