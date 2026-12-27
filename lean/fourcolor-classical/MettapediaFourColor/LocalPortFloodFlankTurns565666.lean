import MettapediaFourColor.LocalPortFloodFlankTest

/-!
# Component exchanges with a large face on one flank of 565666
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



def flankWait565666 : List ℕ := [0101210103, 0101210201, 0101210202, 0101210203, 0101210303,
      0101230301,
  0102120103, 0102120201, 0102120202, 0102120203, 0102120303, 0102130101, 0102130102, 0102130103,
  0102130201, 0102130202, 0102130203, 0102130301, 0102130302, 0102130303, 0102310101, 0102310303,
  0102320101, 0102320102, 0102320103, 0102320201, 0102320202, 0102320203, 0102320301, 0102320302,
  0102320303, 0102020203, 0102030101, 0102030303]
def flankEnds565666 : List ℕ := [0231213, 0231231, 0231313, 0231321, 0231323, 0232121, 0232123,
      0232131,
  0232313, 0232321, 0232323, 0323121, 0323131, 0323132, 0323212, 1230323]

private def stage565666_0 : List (Exchange 10) :=
  [⟨0101210201, 2, 4, [(0121010201, 0232313), (0101010201, 0232313), (0101230201, 0323132),
      (0101230203, 0323131)], []⟩,
   ⟨0101210202, 2, 4, [(0121010202, 0232313), (0101010202, 0232313), (0101230202, 0323131)], []⟩,
   ⟨0101210203, 2, 4, [(0121010203, 1303232), (0101010203, 0323212), (0101230203, 0323131),
      (0101230201, 0323132)], []⟩,
   ⟨0101210303, 2, 4, [(0121010303, 0232321), (0101010303, 0232321), (0101230303, 0323121),
      (0101230103, 0323121), (0101230101, 0323132)], []⟩,
   ⟨0102020203, 3, 2, [(0132020203, 2303131), (0101020203, 0232131), (0101010203, 0323212),
      (0101010103, 0232321)], []⟩]

private theorem stage565666_0_ready :
    Covers rim565666 (addTurns stage565666_0 []) :=
  Covers.extend (no_words _) _ (by decide +kernel)

private def stage565666_0_words := addTurns stage565666_0 []

private def stage565666_1 : List (Exchange 10) :=
  [⟨0102030101, 3, 2, [(0132030101, 1303232), (0101030101, 0232123), (0101030201, 0323132),
      (0101030202, 0232131)], []⟩,
   ⟨0102130101, 3, 2, [(0132130101, 1303232), (0101230101, 0323132), (0101230201, 0323132),
      (0101230202, 0323131)], []⟩,
   ⟨0102130103, 3, 2, [(0132130103, 1303232), (0101230103, 0323121), (0101230203, 0323131)], []⟩,
   ⟨0102130201, 3, 2, [(0132130201, 1303232), (0101230201, 0323132), (0101230101, 0323132),
      (0101230102, 0323121)], []⟩,
   ⟨0102130203, 3, 2, [(0132130203, 1303232), (0101230203, 0323131), (0101230103, 0323121)], []⟩]

private theorem stage565666_1_ready :
    Covers rim565666 (addTurns stage565666_1 stage565666_0_words) :=
  Covers.extend stage565666_0_ready _ (by decide +kernel)

private def stage565666_1_words := addTurns stage565666_1 stage565666_0_words

private def stage565666_2 : List (Exchange 10) :=
  [⟨0102320102, 2, 1, [(0302320102, 3210121), (0120320102, 0232121), (0120302102, 0232131)], []⟩,
   ⟨0102320103, 2, 1, [(0302320103, 3210121), (0120320103, 0232121), (0120302103, 0232131),
      (0120302123, 0232131)], []⟩,
   ⟨0102320301, 3, 4, [(0201320301, 0132123), (0101320301, 0232123), (0102020301, 0231313),
      (0102310301, 0231213), (0102310302, 0231213)], []⟩,
   ⟨0102320302, 2, 3, [(0120320302, 0232121), (0102120302, 1230323), (0102120102, 1230323)], []⟩,
   ⟨0120130202, 1, 4, [(0121030202, 0232131), (0120120202, 0232313), (0120120302, 0232313),
      (0120120303, 0232321)], []⟩]

private theorem stage565666_2_ready :
    Covers rim565666 (addTurns stage565666_2 stage565666_1_words) :=
  Covers.extend stage565666_1_ready _ (by decide +kernel)

private def stage565666_2_words := addTurns stage565666_2 stage565666_1_words

private def stage565666_3 : List (Exchange 10) :=
  [⟨0132030303, 1, 1, [(0123030303, 3202121), (0123020303, 3202121), (0123121203, 1302032),
      (0132131313, 1303202)], []⟩,
   ⟨0120130302, 1, 4, [(0121030302, 0232121), (0120120302, 0232313), (0120131302, 1232023),
      (0120131312, 1232023)], []⟩,
   ⟨0132120103, 1, 5, [(0132020103, 2303131), (0132130103, 1303232), (0132121013, 1303032)], []⟩,
   ⟨0132010303, 3, 2, [(0102010303, 0231321), (0131010303, 0323212), (0131020303, 0323121)], []⟩,
   ⟨0102121203, 3, 1, [(0202121203, 2313031), (0132121203, 1303032)], []⟩]

private theorem stage565666_3_ready :
    Covers rim565666 (addTurns stage565666_3 stage565666_2_words) :=
  Covers.extend stage565666_2_ready _ (by decide +kernel)

private def stage565666_3_words := addTurns stage565666_3 stage565666_2_words

private def stage565666_4 : List (Exchange 10) :=
  [⟨0101210103, 2, 5, [(0121010103, 0232321), (0101010103, 0232321), (0101230103, 0323121),
      (0101212103, 1323032), (0101210301, 1230323)], [0101210303]⟩,
   ⟨0102320203, 3, 3, [(0201320203, 0132132), (0101320203, 0232131), (0102310203, 0231231),
      (0102310103, 0231231)], [0102020203]⟩,
   ⟨0102130202, 2, 0, [(0302130202, 0213213)], [0120130202]⟩,
   ⟨0102030303, 3, 3, [(0101030303, 0232121)], [0132030303]⟩,
   ⟨0102130302, 2, 3, [(0302130302, 0213213), (0102310302, 0231213),
      (0102310102, 0231231)], [0120130302]⟩]

private theorem stage565666_4_ready :
    Covers rim565666 (addTurns stage565666_4 stage565666_3_words) :=
  Covers.extend stage565666_3_ready _ (by decide +kernel)

private def stage565666_4_words := addTurns stage565666_4 stage565666_3_words

private def stage565666_5 : List (Exchange 10) :=
  [⟨0102021313, 1, 8, [(0103031213, 0321232), (0102020303, 0231321), (0102021303, 0231321),
      (0102021312, 0231323)], [0102130203]⟩]

private theorem stage565666_5_ready :
    Covers rim565666 (addTurns stage565666_5 stage565666_4_words) :=
  Covers.extend stage565666_4_ready _ (by decide +kernel)

private def stage565666_5_words := addTurns stage565666_5 stage565666_4_words

private def stage565666_6 : List (Exchange 10) :=
  [⟨0101230301, 2, 4, [(0121030301, 0232123), (0101030301, 0232123), (0101210301, 1230323),
      (0101210101, 1230323)], [0101210103]⟩,
   ⟨0102120202, 1, 4, [(0102020202, 0231313), (0102121212, 1230303)], [0102130202, 0102130302]⟩,
   ⟨0102120103, 3, 2, [], [0132120103, 0101210103, 0101210203]⟩]

private theorem stage565666_6_ready :
    Covers rim565666 (addTurns stage565666_6 stage565666_5_words) :=
  Covers.extend stage565666_5_ready _ (by decide +kernel)

private def stage565666_6_words := addTurns stage565666_6 stage565666_5_words

private def stage565666_7 : List (Exchange 10) :=
  [⟨0102320202, 2, 3, [(0120320202, 0232131)], [0102120202]⟩,
   ⟨0102130102, 1, 4, [(0102030102, 0231231), (0102120102, 1230323)], [0102120103]⟩,
   ⟨0102120303, 1, 9, [(0102131212, 1230203), (0102121212, 1230303),
      (0102120302, 1230323)], [0102021313, 0102120202]⟩]

private theorem stage565666_7_ready :
    Covers rim565666 (addTurns stage565666_7 stage565666_6_words) :=
  Covers.extend stage565666_6_ready _ (by decide +kernel)

private def stage565666_7_words := addTurns stage565666_7 stage565666_6_words

private def stage565666_8 : List (Exchange 10) :=
  [⟨0102310101, 3, 9, [(0132013131, 1303202), (0101320202, 0232131), (0102310202, 0231213),
      (0102310102, 0231231)], [0102320202]⟩,
   ⟨0102320303, 2, 3, [(0120320303, 0232121), (0102120101, 1230323)], [0102120303, 0102120103]⟩,
   ⟨0102120203, 1, 6, [(0103130203, 1320232), (0102031203, 0231231),
      (0102120302, 1230323)], [0102121203, 0102120303]⟩]

private theorem stage565666_8_ready :
    Covers rim565666 (addTurns stage565666_8 stage565666_7_words) :=
  Covers.extend stage565666_7_ready _ (by decide +kernel)

private def stage565666_8_words := addTurns stage565666_8 stage565666_7_words

private def stage565666_9 : List (Exchange 10) :=
  [⟨0102320101, 3, 3, [(0201320101, 0132123), (0101320101, 0232123), (0102020101, 0231323),
      (0102310201, 0231213), (0102310202, 0231213)], [0102310101]⟩,
   ⟨0102320201, 3, 4, [(0201320201, 0132132), (0131020201, 0323132), (0102020201, 0231313),
      (0102310201, 0231213), (0102310102, 0231231)], [0102310101]⟩,
   ⟨0102310303, 3, 4, [(0131010303, 0323212), (0102010303, 0231321)], [0132010303, 0102320303]⟩,
   ⟨0102130303, 1, 4, [(0103030303, 0321212),
      (0102121212, 1230303)], [0102030303, 0102120303, 0102120203]⟩]

private theorem stage565666_9_ready :
    Covers rim565666 (addTurns stage565666_9 stage565666_8_words) :=
  Covers.extend stage565666_8_ready _ (by decide +kernel)

private def stage565666_9_words := addTurns stage565666_9 stage565666_8_words

private def stage565666_10 : List (Exchange 10) :=
  [⟨0102120201, 2, 3, [(0120120201, 0232313)], [0102320201, 0102320203]⟩]

private theorem stage565666_10_ready :
    Covers rim565666 (addTurns stage565666_10 stage565666_9_words) :=
  Covers.extend stage565666_9_ready _ (by decide +kernel)

private def stage565666_10_words := addTurns stage565666_10 stage565666_9_words

private def stage565666_11 : List (Exchange 10) :=
  [⟨0102130301, 1, 4, [(0102030301, 0231213), (0102120301, 1230323)], [0102120201]⟩]

private theorem stage565666_11_ready :
    Covers rim565666 (addTurns stage565666_11 stage565666_10_words) :=
  Covers.extend stage565666_10_ready _ (by decide +kernel)

theorem flankTurns565666 : Covers rim565666 flankWait565666 :=
  stage565666_11_ready.select (by decide +kernel)

end Flood

end
end FourColor.Augment.Local.Port.Height
