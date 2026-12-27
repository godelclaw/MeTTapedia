import MettapediaFourColor.LocalPortFloodBuildTurns

/-!
# Short exchanges for the 565556 ring
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

def stalls565556 : List ℕ := [01201013, 01201023, 01201031, 01202013, 01202023, 01202031,
      01203013, 01203031]
def stops565556 : List ℕ := [0232323, 0232313, 0232321, 0231323, 0231313, 0231321, 0232123,
      0231213, 0231231, 0232121]

private def wave565556_0 : List (Exchange 8) :=
  [⟨01201013, 1, 1, [(01301013, 0323232), (01210103, 0232321)], []⟩,
   ⟨01201031, 1, 1, [(01301031, 0323212), (01210131, 1302302)], []⟩,
   ⟨01202013, 1, 1, [(01302013, 0323132), (01303013, 0321232), (01212103, 1303032)], []⟩]

private theorem wave565556_0_ready : Covers rim565556 (addTurns wave565556_0 []) :=
  Covers.extend (no_words _) _ (by decide +kernel)

private def wave565556_0_words := addTurns wave565556_0 []

private def wave565556_1 : List (Exchange 8) :=
  [⟨01202023, 1, 1, [(01302023, 0323131), (01212023, 2303131), (01212123, 2303031)], []⟩,
   ⟨01203013, 1, 1, [(01303013, 0321232), (01302013, 0323132), (01213103, 1302032)], []⟩,
   ⟨01210123, 2, 2, [(01010123, 0323231), (01230123, 2301301), (01212123, 2303031),
      (01212103, 1303032)], []⟩]

private theorem wave565556_1_ready : Covers rim565556 (addTurns wave565556_1 wave565556_0_words) :=
  Covers.extend wave565556_0_ready _ (by decide +kernel)

private def wave565556_1_words := addTurns wave565556_1 wave565556_0_words

private def wave565556_2 : List (Exchange 8) :=
  [⟨01202301, 2, 0, [(03202301, 0213123), (01020301, 0231213), (01020321, 0231213)], []⟩,
   ⟨01230301, 2, 2, [(01030301, 0321212), (01210301, 0232123), (01210101, 0232323),
      (01210103, 0232321)], []⟩]

private theorem wave565556_2_ready : Covers rim565556 (addTurns wave565556_2 wave565556_1_words) :=
  Covers.extend wave565556_1_ready _ (by decide +kernel)

private def wave565556_2_words := addTurns wave565556_2 wave565556_1_words

private def wave565556_3 : List (Exchange 8) :=
  [⟨01201023, 1, 1, [(01301023, 0323231)], [01210123]⟩,
   ⟨01202031, 3, 4, [(02101031, 0132312), (01202032, 0231321)], [01201031, 01202301]⟩,
   ⟨01203031, 3, 0, [(02103031, 0131212)], [01230301]⟩]

private theorem wave565556_3_ready : Covers rim565556 (addTurns wave565556_3 wave565556_2_words) :=
  Covers.extend wave565556_2_ready _ (by decide +kernel)

theorem turns565556 : Covers rim565556 stalls565556 :=
  wave565556_3_ready.select (by decide +kernel)

end Flood

end
end FourColor.Augment.Local.Port.Height
