import MettapediaFourColor.StraightPoleNetworkRemaining
import MettapediaFourColor.StraightPoleReturnGain

/-!
# Residual gain after excluding unique exterior stripes
-/
namespace FourColor.Augment.Local.Straight.Sphere
open Surround

def ReturnRemaining : Prop := SiteRemaining (fun r => RichSupply r)

theorem return_iff : ResidualGain ↔ ReturnRemaining :=
  site_iff _ (fun d s g six => returns_supply d s g six)

theorem onePair_of_return (h : ReturnRemaining) : OnePair :=
  onePair_of_residual (return_iff.mpr h)

end FourColor.Augment.Local.Straight.Sphere
