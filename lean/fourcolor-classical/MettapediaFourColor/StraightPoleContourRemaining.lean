import MettapediaFourColor.StraightPoleBondRemaining
import MettapediaFourColor.StraightPoleContourGain

/-!
# Residual gain after reducing every failed cut to at most two requests
-/
namespace FourColor.Augment.Local.Straight.Sphere

def ContourRemaining : Prop := SiteRemaining (fun r => ContourSupply r)

theorem contour_iff : ResidualGain ↔ ContourRemaining :=
  site_iff _ (fun d s g six => contour_supply d s g six)

theorem onePair_of_contour (h : ContourRemaining) : OnePair :=
  onePair_of_residual (contour_iff.mpr h)

end FourColor.Augment.Local.Straight.Sphere
