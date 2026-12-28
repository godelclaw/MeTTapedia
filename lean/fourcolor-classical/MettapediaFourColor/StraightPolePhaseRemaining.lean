import MettapediaFourColor.StraightPoleNetworkRemaining
import MettapediaFourColor.StraightPolePhaseGain

/-!
# Residual gain after solving joint component requests
-/
namespace FourColor.Augment.Local.Straight.Sphere
open Surround

def PhaseRemaining : Prop := SiteRemaining (fun r => PhaseSupply r)

theorem phase_iff : ResidualGain ↔ PhaseRemaining :=
  site_iff _ (fun d s g six => phase_supply d s g six)

theorem onePair_of_phase (h : PhaseRemaining) : OnePair :=
  onePair_of_residual (phase_iff.mpr h)

end FourColor.Augment.Local.Straight.Sphere
