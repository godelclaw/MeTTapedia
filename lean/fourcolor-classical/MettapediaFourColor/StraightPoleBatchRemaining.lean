import MettapediaFourColor.StraightPoleNetworkRemaining
import MettapediaFourColor.StraightPoleBatchGain

/-!
# Residual gain after all reachable binary cuts
-/
namespace FourColor.Augment.Local.Straight.Sphere

def BatchRemaining : Prop := SiteRemaining (fun r => BatchSupply r)

theorem batch_iff : ResidualGain ↔ BatchRemaining :=
  site_iff _ (fun d s g six => batch_supply d s g six)

theorem onePair_of_batch (h : BatchRemaining) : OnePair :=
  onePair_of_residual (batch_iff.mpr h)

end FourColor.Augment.Local.Straight.Sphere
