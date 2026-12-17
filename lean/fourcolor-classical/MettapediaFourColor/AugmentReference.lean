import MettapediaFourColor.AugmentFrontier
import MettapediaFourColor.ReferenceRotationMinimal
import MettapediaFourColor.PlaneDrawing
import Mettapedia.GraphTheory.FourColor.PartialCubicDartNormalForm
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
open GoertzelV24CubicSmallBoundaryCycle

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
    let R := minimalRotation A small x
    let G := rotationPrimalGraph R
    let : DecidableRel G.Adj := Classical.decRel _
    let data : Data G := minimalGraphData A small x
    have minimal : GraphBackedVertexMinimalTaitCounterexample data :=
      minimal_graphbacked A small x
    have internal := cubicDualInternallySixConnected_of_vertexMinimalTaitCounterexample data minimal
    have bound := minimal_twenty_vertices A small x
    have cubic := data.toRotationSystem_isCubic_iff.mp minimal.spherical.cubic
    have big := lt_of_lt_of_le (by decide : 10 < 20) bound
    obtain ⟨tri,sq⟩ := PartialCubicDartSeparation.Realization.girth_of_cyclicallyFive
      data (fun v => (degree_instance_independent v _ _).trans (cubic v))
        internal.1 (lt_trans (by decide : 6 < 10) big)
    have conn := minimal.primalConnected
    rw [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq] at conn
    have g : Geometry G :=
      ⟨fun v => (degree_instance_independent v _ _).trans (cubic v),
        fun {a b d} => tri a b d,
        fun {a b d e} ab bd de ea ne' => Classical.byContradiction
          (sq a b d e ab bd de ea ne'),conn,big⟩
    exact graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable data minimal
      (from_cut g (h G data minimal.toBridgelessSphericalCubicMapData internal bound))

theorem fourColor_of_remaining (h : Remaining) : FourColorTheorem :=
  fourColorTheorem_of_unavoidability (no_minimal h)

theorem drawing_of_remaining (h : Remaining) {V : Type*} [Finite V] {G : SimpleGraph V}
    (d : PlaneDrawing G) : G.Colorable 4 :=
  d.colorable (fourColor_of_remaining h)

end
end FourColor.Augment
