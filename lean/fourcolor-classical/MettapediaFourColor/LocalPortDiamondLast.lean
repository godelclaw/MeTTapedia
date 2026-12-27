import MettapediaFourColor.LocalPortDiamondSigns

/-!
# The second cancellation on named rims
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open Fin.NatCast

set_option maxHeartbeats 2600000 in
-- Check the five remaining sites after fixing three consecutive names.
theorem secondBack : ∀ i j k l m : Ink,
    Right second Two ![0,(0,1),0,i,j,k,l,m] := by
  decide +kernel

set_option maxHeartbeats 2600000 in
-- Check the five remaining sites after fixing three consecutive names.
theorem secondAcross : ∀ i j k l m : Ink,
    Right second Two ![0,(0,1),(1,0),i,j,k,l,m] := by
  decide +kernel

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
