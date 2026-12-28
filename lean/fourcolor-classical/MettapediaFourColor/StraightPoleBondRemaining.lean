import MettapediaFourColor.StraightPoleDiameterRemaining
import MettapediaFourColor.StraightPoleBondGain

/-!
# Residual gain after testing every separating bond for odd walks
-/
namespace FourColor.Augment.Local.Straight.Sphere

def BondRemaining : Prop := SiteRemaining (fun r => ObstructionSupply r)

theorem bond_iff : ResidualGain ↔ BondRemaining :=
  site_iff _ (fun d s g six => obstruction_supply d s g six)

theorem onePair_of_bond (h : BondRemaining) : OnePair :=
  onePair_of_residual (bond_iff.mpr h)

end FourColor.Augment.Local.Straight.Sphere
