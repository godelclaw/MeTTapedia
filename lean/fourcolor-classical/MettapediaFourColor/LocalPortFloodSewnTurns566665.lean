import MettapediaFourColor.LocalPortFloodSewnTurns565665

/-!
# Short exchanges for the 566665 ring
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

def stalls566665 : List ℕ := [0120101012, 0120101021, 0120101023, 0120102021,
      0120102023, 0120103021, 0120103023, 0120103032, 0120201023, 0120202021,
      0120202023, 0120203021, 0120203031, 0120301023, 0120303021]
def stops566665 : List ℕ := [0232321, 0232323, 0232313, 0232131, 0232121, 0232123,
      0231231, 0231321, 0231213, 0231323]

private def wave566665_0 : List (Exchange 10) :=
  [⟨0120101012, 2, 6, [(0320303012, 0212131), (0120303012, 0231231), (0120103012,
      0232131), (0120101212, 1232303)], []⟩,
   ⟨0120101021, 1, 1, [(0130101021, 0323232), (0121010121, 1202303)], []⟩,
   ⟨0120101023, 1, 1, [(0130101023, 0323212), (0121010123, 1302302)], []⟩]

private theorem wave566665_0_ready : Covers rim566665 (addTurns wave566665_0 []) :=
  Covers.extend (no_words _) _ (by decide +kernel)

private def wave566665_0_words := addTurns wave566665_0 []

private def wave566665_1 : List (Exchange 10) :=
  [⟨0120102021, 1, 1, [(0130102021, 0323132), (0130103021, 0323132), (0121012121, 1202303)], []⟩,
   ⟨0120102023, 3, 0, [(0210102023, 0132312), (0210202023, 0131312), (0210201023,
      0131212), (0123132323, 3202101)], []⟩,
   ⟨0120103021, 1, 1, [(0130103021, 0323132), (0121013021, 1303232), (0121013121, 1203203)], []⟩]

private theorem wave566665_1_ready : Covers rim566665 (addTurns wave566665_1 wave566665_0_words) :=
  Covers.extend wave566665_0_ready _ (by decide +kernel)

private def wave566665_1_words := addTurns wave566665_1 wave566665_0_words

private def wave566665_2 : List (Exchange 10) :=
  [⟨0120201023, 1, 1, [(0130201023, 0321212), (0130301023, 0321212), (0121210123, 1303202)], []⟩,
   ⟨0120203021, 1, 1, [(0130203021, 0321232), (0121203021, 1303232), (0121213021,
      1303232), (0121213121, 1203203)], []⟩,
   ⟨0120301023, 1, 1, [(0130301023, 0321212), (0130201023, 0321212), (0121310123, 1302302)], []⟩]

private theorem wave566665_2_ready : Covers rim566665 (addTurns wave566665_2 wave566665_1_words) :=
  Covers.extend wave566665_1_ready _ (by decide +kernel)

private def wave566665_2_words := addTurns wave566665_2 wave566665_1_words

private def wave566665_3 : List (Exchange 10) :=
  [⟨0120303021, 1, 1, [(0130303021, 0321232), (0130203021, 0321232), (0130202021,
      0323132), (0121313121, 1230203)], []⟩,
   ⟨0102123232, 3, 0, [(0202123232, 2130103), (0132123232, 2303101), (0132120232,
      2303101), (0132120202, 2303131)], []⟩,
   ⟨0131302021, 1, 7, [(0121203021, 1303232), (0131203021, 0323132), (0131312121,
      1202303), (0131302121, 1202303), (0131302031, 1202323)], []⟩]

private theorem wave566665_3_ready : Covers rim566665 (addTurns wave566665_3 wave566665_2_words) :=
  Covers.extend wave566665_2_ready _ (by decide +kernel)

private def wave566665_3_words := addTurns wave566665_3 wave566665_2_words

private def wave566665_4 : List (Exchange 10) :=
  [⟨0131312021, 1, 6, [(0121213021, 1303232), (0131213021, 0323232), (0131313021,
      1320232), (0131312121, 1202303)], []⟩,
   ⟨0121203031, 1, 7, [(0131302031, 1202323), (0121302031, 0232123), (0121213131,
      1203023), (0121203131, 1203203), (0121203021, 1303232)], []⟩,
   ⟨0131210103, 2, 8, [(0131012123, 1302302), (0131212123, 1320302), (0131210123,
      1303202), (0131210101, 0323232)], []⟩]

private theorem wave566665_4_ready : Covers rim566665 (addTurns wave566665_4 wave566665_3_words) :=
  Covers.extend wave566665_3_ready _ (by decide +kernel)

private def wave566665_4_words := addTurns wave566665_4 wave566665_3_words

private def wave566665_5 : List (Exchange 10) :=
  [⟨0131310103, 2, 8, [(0131312123, 1302302), (0131310123, 1302302), (0131310101, 1202323)], []⟩,
   ⟨0121212103, 1, 9, [(0120202013, 0231321), (0121303012, 0232131), (0121213102,
      2303031), (0121212102, 2303031)], []⟩]

private theorem wave566665_5_ready : Covers rim566665 (addTurns wave566665_5 wave566665_4_words) :=
  Covers.extend wave566665_4_ready _ (by decide +kernel)

private def wave566665_5_words := addTurns wave566665_5 wave566665_4_words

private def wave566665_6 : List (Exchange 10) :=
  [⟨0120103032, 2, 8, [(0120301012, 0231231), (0120101212, 1232303), (0120103012,
      0232131)], [0102123232, 0120101012]⟩,
   ⟨0120202021, 1, 1, [(0130202021, 0323132), (0130303021, 0321232), (0121212121,
      1230303)], [0131302021, 0131312021]⟩,
   ⟨0120203031, 1, 3, [(0120303031, 0232123), (0120302031, 0231323), (0120312121,
      1232303)], [0121203031]⟩]

private theorem wave566665_6_ready : Covers rim566665 (addTurns wave566665_6 wave566665_5_words) :=
  Covers.extend wave566665_5_ready _ (by decide +kernel)

private def wave566665_6_words := addTurns wave566665_6 wave566665_5_words

private def wave566665_7 : List (Exchange 10) :=
  [⟨0121210103, 1, 1, [(0120201013, 0231321)], [0131210103, 0131310103]⟩]

private theorem wave566665_7_ready : Covers rim566665 (addTurns wave566665_7 wave566665_6_words) :=
  Covers.extend wave566665_6_ready _ (by decide +kernel)

private def wave566665_7_words := addTurns wave566665_7 wave566665_6_words

private def wave566665_8 : List (Exchange 10) :=
  [⟨0120103023, 1, 9, [(0121013123, 1303202), (0120102032, 0232313)], [0120103032]⟩,
   ⟨0121212123, 2, 8, [(0101010103, 0232321), (0121010103, 0232321), (0121212121,
      1230303)], [0121210103, 0121212103]⟩]

private theorem wave566665_8_ready : Covers rim566665 (addTurns wave566665_8 wave566665_7_words) :=
  Covers.extend wave566665_7_ready _ (by decide +kernel)

private def wave566665_8_words := addTurns wave566665_8 wave566665_7_words

private def wave566665_9 : List (Exchange 10) :=
  [⟨0120202023, 1, 1, [(0130202023, 0321312), (0130302023, 0321312), (0130303023,
      0321212)], [0121212123]⟩]

private theorem wave566665_9_ready : Covers rim566665 (addTurns wave566665_9 wave566665_8_words) :=
  Covers.extend wave566665_8_ready _ (by decide +kernel)

theorem turns566665 : Covers rim566665 stalls566665 :=
  wave566665_9_ready.select (by decide +kernel)

end Flood

end
end FourColor.Augment.Local.Port.Height
