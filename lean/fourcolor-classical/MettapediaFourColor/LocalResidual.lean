import MettapediaFourColor.LocalExchange
import MettapediaFourColor.LocalGeometric
import MettapediaFourColor.LocalReversal

/-! # Conditional map and drawing consequences of the geometric exchange -/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section

theorem fourColor_of_residual (h : ResidualGain) : FourColorTheorem :=
  fourColor_of_onePair (onePair_of_residual h)

theorem drawing_of_residual (h : ResidualGain) {W : Type*} [Finite W] {H : SimpleGraph W}
    (d : PlaneDrawing H) : H.Colorable 4 :=
  d.colorable (fourColor_of_residual h)

end
end FourColor.Augment.Local
