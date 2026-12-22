import MettapediaFourColor.LocalOnePair
import MettapediaFourColor.LocalPrice
import MettapediaFourColor.LocalFlow
import MettapediaFourColor.AugmentReference

/-!
# A one-pair target for the spherical geometric step

One-zero flows are supplied independently for *each* edge by the
smaller-map argument. The exchange principle in `LocalOnePair` remains open.
The reduction to a minimal map uses the Gonthier–Werner argument
in Chris Emery's Lean port.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24SimpleGraphTaitBridge
open GoertzelV24FaceDualConnectedness ReferenceRotationRealization
open GoertzelV24CubicSmallBoundaryCycle

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

theorem no_minimal_one (h : OnePair) {D : Type} [Finite D] (A : Hypermap D) :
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
    have all := fun i j (e : G.Adj i j) => single_of_minimal data minimal e
    have sphere := minimal.toBridgelessSphericalCubicMapData
    exact graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable data minimal
      (spherical_of_onePair h data sphere internal bound g all)

theorem fourColor_of_onePair (h : OnePair) : FourColorTheorem :=
  fourColorTheorem_of_unavoidability (no_minimal_one h)

theorem drawing_of_onePair (h : OnePair) {V : Type*} [Finite V] {G : SimpleGraph V}
    (d : PlaneDrawing G) : G.Colorable 4 :=
  d.colorable (fourColor_of_onePair h)

end
end FourColor.Augment.Local
