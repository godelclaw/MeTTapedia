import MettapediaFourColor.StraightPoleNetworkRemaining
import MettapediaFourColor.StraightPoleDiameterGain

/-!
# Residual gain after requiring simultaneous diameter connections
-/
namespace FourColor.Augment.Local.Straight.Sphere

def DiameterRemaining : Prop := SiteRemaining (fun r => DiameterSupply r)

theorem diameter_iff : ResidualGain ↔ DiameterRemaining :=
  site_iff _ (fun d s g six => diameter_supply d s g six)

theorem onePair_of_diameter (h : DiameterRemaining) : OnePair :=
  onePair_of_residual (diameter_iff.mpr h)

end FourColor.Augment.Local.Straight.Sphere
