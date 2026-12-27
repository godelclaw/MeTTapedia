import MettapediaFourColor.LocalPortFloodSewnRims

/-!
# Short exchanges for the 565565 ring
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

def stalls565565 : List ℕ := [01201012, 01201021, 01201023, 01202021, 01202023, 01203021]
def stops565565 : List ℕ := [0232321, 0232323, 0232313, 0231321, 0231323, 0231231]

private def wave565565_0 : List (Exchange 8) :=
  [⟨01201012, 2, 0, [(03201012, 0213231), (03203012, 0212131), (01021212, 1230303)], []⟩,
   ⟨01201021, 1, 1, [(01301021, 0323232), (01210121, 1202303)], []⟩,
   ⟨01201023, 1, 1, [(01301023, 0323212), (01210123, 1302302)], []⟩]

private theorem wave565565_0_ready : Covers rim565565 (addTurns wave565565_0 []) :=
  Covers.extend (no_words _) _ (by decide +kernel)

private def wave565565_0_words := addTurns wave565565_0 []

private def wave565565_1 : List (Exchange 8) :=
  [⟨01202021, 1, 1, [(01302021, 0323132), (01303021, 0321232), (01212121, 1230303)], []⟩,
   ⟨01203021, 1, 1, [(01303021, 0321232), (01302021, 0323132), (01213121, 1230203)], []⟩,
   ⟨01212123, 2, 2, [(01012123, 1320302), (01232123, 2301301), (01210123, 1302302),
      (01210103, 0232321)], []⟩]

private theorem wave565565_1_ready : Covers rim565565 (addTurns wave565565_1 wave565565_0_words) :=
  Covers.extend wave565565_0_ready _ (by decide +kernel)

private def wave565565_1_words := addTurns wave565565_1 wave565565_0_words

private def wave565565_2 : List (Exchange 8) :=
  [⟨01202023, 1, 1, [(01302023, 0321312), (01303023, 0321212)], [01212123]⟩]

private theorem wave565565_2_ready : Covers rim565565 (addTurns wave565565_2 wave565565_1_words) :=
  Covers.extend wave565565_1_ready _ (by decide +kernel)

theorem turns565565 : Covers rim565565 stalls565565 :=
  wave565565_2_ready.select (by decide +kernel)

end Flood

end
end FourColor.Augment.Local.Port.Height
