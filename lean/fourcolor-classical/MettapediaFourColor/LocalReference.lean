import MettapediaFourColor.LocalSphericalSelection
import MettapediaFourColor.ReferenceRotationSphere
import MettapediaFourColor.PlaneDrawing
import FourColor.FourColorTheorem

/-!
# From a successful exchange to arbitrary plane drawings

The spherical argument supplies the Tait colouring on the actual darts.
Chris Emery's port of the Gonthier–Werner map reduction transfers the
conclusion to plane maps. The exchange premise is still open.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor ReferenceRotationRealization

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
    exact minimal_not_tait A x small (tait_of_onePair h _ (minimal_mapClass A x small))

theorem fourColor_of_onePair (h : OnePair) : FourColorTheorem :=
  fourColorTheorem_of_unavoidability (no_minimal_one h)

theorem drawing_of_onePair (h : OnePair) {V : Type*} [Finite V] {G : SimpleGraph V}
    (d : PlaneDrawing G) : G.Colorable 4 :=
  d.colorable (fourColor_of_onePair h)

theorem fourColor_of_residual (h : ResidualGain) : FourColorTheorem :=
  fourColor_of_onePair (onePair_of_residual h)

theorem drawing_of_residual (h : ResidualGain) {W : Type*} [Finite W] {H : SimpleGraph W}
    (d : PlaneDrawing H) : H.Colorable 4 :=
  d.colorable (fourColor_of_residual h)

end FourColor.Augment.Local
