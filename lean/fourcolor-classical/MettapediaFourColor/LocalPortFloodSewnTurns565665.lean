import MettapediaFourColor.LocalPortFloodSewnTurns565565

/-!
# Short exchanges for the 565665 ring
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

def stalls565665 : List ℕ := [012012012, 012012021, 012012023, 012013012, 012013013,
      012013021, 012013023, 012013031, 012013032, 012021012, 012021021, 012021023,
      012023012, 012023013, 012023021, 012023023, 012023031, 012023032, 012031013,
      012031021, 012031023, 012031031, 012032021, 012032023, 012032032]
def stops565665 : List ℕ := [0232321, 0232323, 0232313, 0231321, 0231323, 0231313,
      0231231, 0231213, 0232131, 0232121, 0232123]

private def wave565665_0 : List (Exchange 9) :=
  [⟨012012012, 2, 4, [(032032012, 0212131), (012032012, 0232131), (012010212, 1232303)], []⟩,
   ⟨012012021, 1, 6, [(012102121, 1202303), (012012121, 1232303), (012012031, 0232323)], []⟩,
   ⟨012013021, 1, 1, [(013013021, 0323232), (012103021, 1303232), (012103121, 1203203)], []⟩]

private theorem wave565665_0_ready : Covers rim565665 (addTurns wave565665_0 []) :=
  Covers.extend (no_words _) _ (by decide +kernel)

private def wave565665_0_words := addTurns wave565665_0 []

private def wave565665_1 : List (Exchange 9) :=
  [⟨012013031, 1, 4, [(012103031, 0232123), (012012031, 0232323), (012013131, 1232023)], []⟩,
   ⟨012023012, 1, 1, [(013023012, 0323131), (012123012, 2303131), (012123102, 2303031)], []⟩,
   ⟨012031031, 3, 4, [(012301031, 1202323), (012032031, 0232123), (012031301, 1232023)], []⟩]

private theorem wave565665_1_ready : Covers rim565665 (addTurns wave565665_1 wave565665_0_words) :=
  Covers.extend wave565665_0_ready _ (by decide +kernel)

private def wave565665_1_words := addTurns wave565665_1 wave565665_0_words

private def wave565665_2 : List (Exchange 9) :=
  [⟨012103023, 3, 0, [(021203023, 0131212), (012130323, 3202101)], []⟩,
   ⟨030231032, 1, 0, [(020231032, 0131213), (021321032, 2101313), (031230132, 3201201)], []⟩,
   ⟨010213232, 3, 5, [(020123232, 2130103), (013120232, 2303101), (010210232,
      1230303), (010213132, 1230203), (010213131, 1230203)], []⟩]

private theorem wave565665_2_ready : Covers rim565665 (addTurns wave565665_2 wave565665_1_words) :=
  Covers.extend wave565665_1_ready _ (by decide +kernel)

private def wave565665_2_words := addTurns wave565665_2 wave565665_1_words

private def wave565665_3 : List (Exchange 9) :=
  [⟨012021212, 3, 0, [(021021212, 2131303), (012321212, 2301031)], []⟩,
   ⟨012120123, 2, 2, [(010120123, 1320302), (012320123, 2301301), (012102123,
      1302302), (012102103, 0232321)], []⟩,
   ⟨012123103, 2, 8, [(010103123, 1323202), (012103123, 1303202), (012121301,
      1203023), (012123101, 1203023)], []⟩]

private theorem wave565665_3_ready : Covers rim565665 (addTurns wave565665_3 wave565665_2_words) :=
  Covers.extend wave565665_2_ready _ (by decide +kernel)

private def wave565665_3_words := addTurns wave565665_3 wave565665_2_words

private def wave565665_4 : List (Exchange 9) :=
  [⟨012130123, 3, 0, [(021230123, 3101202), (012103123, 1303202)], []⟩,
   ⟨010230232, 3, 0, [(020230232, 2130103), (020130232, 2130103), (013203232,
      2303101), (013203202, 2303131)], []⟩,
   ⟨013131312, 3, 2, [(010131312, 1230203), (013231312, 3201201), (013101312,
      1203203), (013101012, 0323231)], []⟩]

private theorem wave565665_4_ready : Covers rim565665 (addTurns wave565665_4 wave565665_3_words) :=
  Covers.extend wave565665_3_ready _ (by decide +kernel)

private def wave565665_4_words := addTurns wave565665_4 wave565665_3_words

private def wave565665_5 : List (Exchange 9) :=
  [⟨012320323, 2, 3, [(030120323, 3120102), (012120323, 2303101), (012302323,
      3202101), (012302303, 3202121)], []⟩,
   ⟨013203031, 1, 6, [(013213131, 1203023), (013203131, 1203203), (013203021, 1303232)], []⟩,
   ⟨010103032, 2, 0, [(030103032, 0123213), (030303032, 0121213), (030301032,
      0121213), (012123232, 2303101)], []⟩]

private theorem wave565665_5_ready : Covers rim565665 (addTurns wave565665_5 wave565665_4_words) :=
  Covers.extend wave565665_4_ready _ (by decide +kernel)

private def wave565665_5_words := addTurns wave565665_5 wave565665_4_words

private def wave565665_6 : List (Exchange 9) :=
  [⟨012131013, 3, 4, [(012101013, 0232321), (012132013, 0232121), (012131313, 3202021)], []⟩,
   ⟨021313131, 1, 3, [(031213131, 1203023), (021213131, 1303202), (021303131,
      3101202), (021312131, 1302302), (021312121, 1302032)], []⟩,
   ⟨010231313, 3, 2, [(013231313, 3201021), (010131313, 1320202), (010132313,
      0232121), (010201013, 0231321)], []⟩]

private theorem wave565665_6_ready : Covers rim565665 (addTurns wave565665_6 wave565665_5_words) :=
  Covers.extend wave565665_5_ready _ (by decide +kernel)

private def wave565665_6_words := addTurns wave565665_6 wave565665_5_words

private def wave565665_7 : List (Exchange 9) :=
  [⟨012013012, 1, 4, [(012103012, 0232131), (012012013, 0232321)], [012012012]⟩,
   ⟨012013013, 1, 4, [(012103013, 0232121), (012012013, 0232321)], [012012012]⟩,
   ⟨012013023, 1, 1, [(013013023, 0323212), (012103123, 1303202)], [012103023]⟩]

private theorem wave565665_7_ready : Covers rim565665 (addTurns wave565665_7 wave565665_6_words) :=
  Covers.extend wave565665_6_ready _ (by decide +kernel)

private def wave565665_7_words := addTurns wave565665_7 wave565665_6_words

private def wave565665_8 : List (Exchange 9) :=
  [⟨012013032, 2, 0, [(032013032, 0213213)], [030231032, 010213232]⟩,
   ⟨012021012, 2, 4, [(010201012, 0231231)], [012023012, 012021212]⟩,
   ⟨012021021, 1, 7, [(012120121, 1230303), (012021031, 0231323)], [012031031]⟩]

private theorem wave565665_8_ready : Covers rim565665 (addTurns wave565665_8 wave565665_7_words) :=
  Covers.extend wave565665_7_ready _ (by decide +kernel)

private def wave565665_8_words := addTurns wave565665_8 wave565665_7_words

private def wave565665_9 : List (Exchange 9) :=
  [⟨012021023, 1, 1, [(013021023, 0321312), (013031023, 0321212)], [012120123]⟩,
   ⟨012023013, 1, 8, [(012032012, 0232131)], [012123103, 012023012]⟩,
   ⟨012023032, 2, 4, [(010203032, 0231213), (012021032, 0231313)], [012021212]⟩]

private theorem wave565665_9_ready : Covers rim565665 (addTurns wave565665_9 wave565665_8_words) :=
  Covers.extend wave565665_8_ready _ (by decide +kernel)

private def wave565665_9_words := addTurns wave565665_9 wave565665_8_words

private def wave565665_10 : List (Exchange 9) :=
  [⟨012031021, 1, 7, [(012130121, 1230203), (012021031, 0231323)], [012031031]⟩,
   ⟨012031023, 1, 1, [(013031023, 0321212), (013021023, 0321312)], [012130123]⟩,
   ⟨012032032, 2, 7, [(010210212, 1230303), (012010212, 1232303), (012032012,
      0232131)], [010230232]⟩]

private theorem wave565665_10_ready :
    Covers rim565665 (addTurns wave565665_10 wave565665_9_words) :=
  Covers.extend wave565665_9_ready _ (by decide +kernel)

private def wave565665_10_words := addTurns wave565665_10 wave565665_9_words

private def wave565665_11 : List (Exchange 9) :=
  [⟨013132021, 3, 4, [(010102021, 0323132), (013102021, 0323132), (013131021,
      1320232)], [013131312]⟩,
   ⟨010203031, 3, 2, [(010103031, 0232123)], [013203031, 010103032]⟩,
   ⟨012023131, 3, 4, [(012013131, 1232023), (012020131, 0231323), (012020101,
      0231323)], [021313131]⟩]

private theorem wave565665_11_ready :
    Covers rim565665 (addTurns wave565665_11 wave565665_10_words) :=
  Covers.extend wave565665_10_ready _ (by decide +kernel)

private def wave565665_11_words := addTurns wave565665_11 wave565665_10_words

private def wave565665_12 : List (Exchange 9) :=
  [⟨012031313, 2, 0, [(032031313, 3212021)], [010231313]⟩]

private theorem wave565665_12_ready :
    Covers rim565665 (addTurns wave565665_12 wave565665_11_words) :=
  Covers.extend wave565665_11_ready _ (by decide +kernel)

private def wave565665_12_words := addTurns wave565665_12 wave565665_11_words

private def wave565665_13 : List (Exchange 9) :=
  [⟨012012023, 1, 8, [(012102123, 1302302), (012012032, 0232313)], [012013032]⟩,
   ⟨012023021, 1, 1, [(013023021, 0323132), (012123121, 1303032)], [013132021]⟩,
   ⟨012023023, 3, 7, [], [012320323, 012013013, 012023013]⟩]

private theorem wave565665_13_ready :
    Covers rim565665 (addTurns wave565665_13 wave565665_12_words) :=
  Covers.extend wave565665_12_ready _ (by decide +kernel)

private def wave565665_13_words := addTurns wave565665_13 wave565665_12_words

private def wave565665_14 : List (Exchange 9) :=
  [⟨012023031, 2, 1, [(032023031, 0213123), (012021031, 0231323), (012021013,
      0231321)], [010203031]⟩,
   ⟨012031013, 1, 3, [(012021013, 0231321)], [012131013, 012021012]⟩,
   ⟨012032021, 1, 7, [(012132121, 1302032), (012032031, 0232123)], [012023131]⟩]

private theorem wave565665_14_ready :
    Covers rim565665 (addTurns wave565665_14 wave565665_13_words) :=
  Covers.extend wave565665_13_ready _ (by decide +kernel)

private def wave565665_14_words := addTurns wave565665_14 wave565665_13_words

private def wave565665_15 : List (Exchange 9) :=
  [⟨012032023, 3, 7, [(012302323, 3202101), (012032013, 0232121)], [012031313]⟩]

private theorem wave565665_15_ready :
    Covers rim565665 (addTurns wave565665_15 wave565665_14_words) :=
  Covers.extend wave565665_14_ready _ (by decide +kernel)

theorem turns565665 : Covers rim565665 stalls565665 :=
  wave565665_15_ready.select (by decide +kernel)

end Flood

end
end FourColor.Augment.Local.Port.Height
