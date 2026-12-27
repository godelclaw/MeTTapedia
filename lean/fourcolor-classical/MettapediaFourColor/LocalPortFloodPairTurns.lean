import MettapediaFourColor.LocalPortFloodQuadTurns

/-!
# Short exchanges for the 565666 ring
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

def stalls565666 : List ℕ := [0120120203, 0120130101, 0120130102, 0120130103, 0120130201,
      0120130202, 0120130203, 0120130301, 0120130302, 0120130303, 0120210203, 0120230101,
      0120230102, 0120230103, 0120230201, 0120230202, 0120230203, 0120230301, 0120230302,
      0120230303, 0120310101, 0120310303, 0120320201]
def stops565666 : List ℕ := [0232323, 0232321, 0232313, 0231323, 0231321, 0231313, 0231231,
      0231213, 0232123, 0232121, 0232131]

private def wave565666_0 : List (Exchange 10) :=
  [⟨0120120203, 1, 9, [(0121021213, 1302302), (0120131312, 1232023), (0120120302, 0232313),
      (0120120202, 0232313)], []⟩,
   ⟨0120130101, 1, 1, [(0130130101, 0323232), (0121030101, 0232123)], []⟩,
   ⟨0120130102, 1, 4, [(0121030102, 0232121), (0120120102, 0232321), (0120131012, 1232023)], []⟩,
   ⟨0120130103, 1, 1, [(0130130103, 0323231), (0121030103, 0232121), (0121031013, 1303232)], []⟩,
   ⟨0120130201, 1, 1, [(0130130201, 0323212), (0121030201, 1303232), (0121031201, 1303232)], []⟩]

private theorem wave565666_0_ready : Covers rim565666 (addTurns wave565666_0 []) :=
  Covers.extend (no_words _) _ (by decide +kernel)

private def wave565666_0_words := addTurns wave565666_0 []

private def wave565666_1 : List (Exchange 10) :=
  [⟨0120130202, 1, 4, [(0121030202, 0232131), (0120120202, 0232313), (0120120302, 0232313),
      (0120120303, 0232321)], []⟩,
   ⟨0120130203, 1, 1, [(0130130203, 0323212), (0121030203, 0232131), (0121031203, 1303232),
      (0121031213, 1303202)], []⟩,
   ⟨0120130301, 1, 4, [(0121030301, 0232123), (0120120301, 0232313), (0120131301, 1232023)], []⟩,
   ⟨0120130302, 1, 4, [(0121030302, 0232121), (0120120302, 0232313), (0120120202, 0232313),
      (0120131312, 1232023)], []⟩,
   ⟨0120230102, 1, 1, [(0130230102, 0323121), (0121230102, 2303131), (0121231012, 1203023)], []⟩]

private theorem wave565666_1_ready : Covers rim565666 (addTurns wave565666_1 wave565666_0_words) :=
  Covers.extend wave565666_0_ready _ (by decide +kernel)

private def wave565666_1_words := addTurns wave565666_1 wave565666_0_words

private def wave565666_2 : List (Exchange 10) :=
  [⟨0120230103, 1, 1, [(0130230103, 0323121), (0121230103, 2303131), (0121231013, 1303032)], []⟩,
   ⟨0120230202, 2, 0, [(0320230202, 0213131), (0102030202, 0231213)], []⟩,
   ⟨0120230203, 1, 1, [(0130230203, 0323131), (0121230203, 2303131), (0121231203, 1303032),
      (0121231213, 1303032)], []⟩,
   ⟨0120230301, 2, 4, [(0102030301, 0231213), (0120210301, 0231313), (0120210101, 0231323),
      (0120210103, 0231321)], []⟩,
   ⟨0120230302, 2, 4, [(0102030302, 0231213), (0120210302, 0231313), (0120210102, 0231321)], []⟩]

private theorem wave565666_2_ready : Covers rim565666 (addTurns wave565666_2 wave565666_1_words) :=
  Covers.extend wave565666_1_ready _ (by decide +kernel)

private def wave565666_2_words := addTurns wave565666_2 wave565666_1_words

private def wave565666_3 : List (Exchange 10) :=
  [⟨0120310101, 3, 5, [(0123010101, 1202323), (0120320101, 0232123), (0120313101, 1232023),
      (0120310201, 0231213), (0120310202, 0231213)], []⟩,
   ⟨0121201213, 3, 0, [(0212101213, 1303202), (0121231213, 1303032)], []⟩,
   ⟨0102030101, 3, 2, [(0132030101, 1303232), (0101030101, 0232123), (0101030201, 0323132),
      (0101030202, 0232131)], []⟩,
   ⟨0123010303, 2, 2, [(0103010303, 0321212), (0121010303, 0232321), (0121030303, 0232121),
      (0121030103, 0232121), (0123212323, 2301301)], []⟩,
   ⟨0132030303, 1, 1, [(0123030303, 3202121), (0123020303, 3202121), (0123121203, 1302032),
      (0132131313, 1303202)], []⟩]

private theorem wave565666_3_ready : Covers rim565666 (addTurns wave565666_3 wave565666_2_words) :=
  Covers.extend wave565666_2_ready _ (by decide +kernel)

private def wave565666_3_words := addTurns wave565666_3 wave565666_2_words

private def wave565666_4 : List (Exchange 10) :=
  [⟨0120130303, 1, 4, [(0121030303, 0232121), (0120120303, 0232321), (0120120202,
      0232313)], [0120120203]⟩,
   ⟨0120210203, 1, 1, [(0130210203, 0321312), (0130310203, 0321212), (0130310303,
      0321212)], [0121201213]⟩,
   ⟨0120230101, 2, 1, [(0320230101, 0213123), (0120210101, 0231323), (0120210301, 0231313),
      (0120210303, 0231321)], [0102030101]⟩,
   ⟨0120230201, 1, 7, [(0121231201, 1303032), (0120320301, 0232123)], [0120230301]⟩,
   ⟨0120310303, 3, 0, [(0210310303, 0131212)], [0123010303]⟩]

private theorem wave565666_4_ready : Covers rim565666 (addTurns wave565666_4 wave565666_3_words) :=
  Covers.extend wave565666_3_ready _ (by decide +kernel)

private def wave565666_4_words := addTurns wave565666_4 wave565666_3_words

private def wave565666_5 : List (Exchange 10) :=
  [⟨0120320201, 1, 7, [(0121321201, 1302032), (0120320301, 0232123)], [0120230301]⟩,
   ⟨0102030303, 3, 0, [(0202030303, 0131212)], [0132030303]⟩]

private theorem wave565666_5_ready : Covers rim565666 (addTurns wave565666_5 wave565666_4_words) :=
  Covers.extend wave565666_4_ready _ (by decide +kernel)

private def wave565666_5_words := addTurns wave565666_5 wave565666_4_words

private def wave565666_6 : List (Exchange 10) :=
  [⟨0120230303, 2, 1, [(0320230303, 0213121), (0120210303, 0231321), (0120210103, 0231321),
      (0120210101, 0231323)], [0102030303]⟩]

private theorem wave565666_6_ready : Covers rim565666 (addTurns wave565666_6 wave565666_5_words) :=
  Covers.extend wave565666_5_ready _ (by decide +kernel)

theorem turns565666 : Covers rim565666 stalls565666 :=
  wave565666_6_ready.select (by decide +kernel)

end Flood

end
end FourColor.Augment.Local.Port.Height
