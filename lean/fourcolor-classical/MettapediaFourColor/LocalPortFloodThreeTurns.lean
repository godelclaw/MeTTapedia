import MettapediaFourColor.LocalPortFloodPairTurns

/-!
# Short exchanges for the 565656 ring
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

def stalls565656 : List ℕ := [012012013, 012012023, 012012031, 012013021, 012013023,
      012013031, 012013032, 012021031, 012023031]
def stops565656 : List ℕ := [0232323, 0232313, 0232321, 0231321, 0231231]

private def wave565656_0 : List (Exchange 9) :=
  [⟨012012013, 1, 7, [(012102103, 0232321), (012012103, 0232321), (012012012, 0232323)], []⟩,
   ⟨012012031, 3, 0, [(021012031, 0132312), (021021031, 0131312), (012312301, 1202023)], []⟩,
   ⟨012010203, 3, 0, [(021010203, 0132312), (021020203, 0131312), (012313203, 1302032)], []⟩,
   ⟨012103021, 3, 0, [(021203021, 0131213), (012130321, 1230203)], []⟩,
   ⟨012103123, 2, 2, [(010103123, 0323231), (012303123, 3201201), (012123123, 2303031),
      (012123103, 1303032)], []⟩]

private theorem wave565656_0_ready : Covers rim565656 (addTurns wave565656_0 []) :=
  Covers.extend (no_words _) _ (by decide +kernel)

private def wave565656_0_words := addTurns wave565656_0 []

private def wave565656_1 : List (Exchange 9) :=
  [⟨012103031, 3, 0, [(021203031, 0131212), (012130301, 0232123)], []⟩,
   ⟨012130131, 3, 0, [(021230131, 3101202), (012103131, 1303202), (012103101, 1303232)], []⟩,
   ⟨012023101, 1, 1, [(013023101, 1323032), (012123101, 1203023)], []⟩,
   ⟨021020103, 3, 0, [(012020103, 0231321), (012010103, 0232321), (021323103, 2301031)], []⟩,
   ⟨031323031, 2, 4, [(031303031, 0121212), (031321031, 0121312), (031323231, 3101012)], []⟩]

private theorem wave565656_1_ready : Covers rim565656 (addTurns wave565656_1 wave565656_0_words) :=
  Covers.extend wave565656_0_ready _ (by decide +kernel)

private def wave565656_1_words := addTurns wave565656_1 wave565656_0_words

private def wave565656_2 : List (Exchange 9) :=
  [⟨012303031, 3, 0, [(021303031, 3101212), (012030301, 0231213)], []⟩,
   ⟨013120301, 1, 5, [(012031301, 0231213), (013031301, 0321212), (013121301, 1203023),
      (013120201, 0323132)], []⟩,
   ⟨010210302, 2, 0, [(030210302, 0213213), (030230302, 3210121), (012012302, 1232023)], []⟩,
   ⟨010101213, 2, 4, [(012121213, 1303032), (010121213, 1320302), (010103213, 0323132),
      (010101013, 0323232)], []⟩,
   ⟨012310302, 2, 4, [(032130302, 3202121), (012130302, 0232121), (012312302, 1202023)], []⟩]

private theorem wave565656_2_ready : Covers rim565656 (addTurns wave565656_2 wave565656_1_words) :=
  Covers.extend wave565656_1_ready _ (by decide +kernel)

private def wave565656_2_words := addTurns wave565656_2 wave565656_1_words

private def wave565656_3 : List (Exchange 9) :=
  [⟨012012023, 2, 4, [(032032023, 0212131), (012032023, 0232131), (012010201, 0232313)],
      [012010203]⟩,
   ⟨012013021, 1, 4, [(012012021, 0232313)], [012103021, 012012031]⟩,
   ⟨012013023, 1, 1, [(013013023, 0323231), (012103023, 0232131)], [012103123]⟩,
   ⟨012013031, 1, 1, [(013013031, 0323212), (012103131, 1303202)], [012103031]⟩,
   ⟨012031031, 1, 1, [(013031031, 0321212), (013021031, 0321312)], [012130131]⟩]

private theorem wave565656_3_ready : Covers rim565656 (addTurns wave565656_3 wave565656_2_words) :=
  Covers.extend wave565656_2_ready _ (by decide +kernel)

private def wave565656_3_words := addTurns wave565656_3 wave565656_2_words

private def wave565656_4 : List (Exchange 9) :=
  [⟨012020131, 3, 7, [(021010231, 0132312), (012313201, 1302032), (012020101, 0231323),
      (012020132, 0231321)], [012023101]⟩,
   ⟨021021013, 1, 4, [(031031013, 0121232), (021031013, 0131232), (021020102, 0131323)],
      [021020103]⟩,
   ⟨032323031, 3, 1, [(031313031, 3120212), (032020301, 0213123)], [031323031]⟩,
   ⟨010323031, 2, 4, [(010303031, 0321212), (010321031, 0321312), (010321213, 1320302)],
      [012303031]⟩,
   ⟨010123031, 3, 8, [(010123032, 0323121)], [013120301, 010210302]⟩]

private theorem wave565656_4_ready : Covers rim565656 (addTurns wave565656_4 wave565656_3_words) :=
  Covers.extend wave565656_3_ready _ (by decide +kernel)

private def wave565656_4_words := addTurns wave565656_4 wave565656_3_words

private def wave565656_5 : List (Exchange 9) :=
  [⟨012013032, 1, 4, [(012103032, 0232121), (012012032, 0232321)], [012012023]⟩,
   ⟨012021031, 1, 4, [(013031031, 0321212), (012021021, 0231313)], [012031031, 012020131]⟩,
   ⟨021023031, 2, 4, [(021203031, 0131212), (021021031, 0131312)], [021021013]⟩,
   ⟨010101231, 2, 3, [(012101231, 1302302), (010301231, 0321312), (010121231, 1320302),
      (010103213, 0323132)], [010123031]⟩]

private theorem wave565656_5_ready : Covers rim565656 (addTurns wave565656_5 wave565656_4_words) :=
  Covers.extend wave565656_4_ready _ (by decide +kernel)

private def wave565656_5_words := addTurns wave565656_5 wave565656_4_words

private def wave565656_6 : List (Exchange 9) :=
  [⟨012323031, 2, 1, [(010303031, 0321212)], [032323031, 010323031, 010101231, 010101213]⟩]

private theorem wave565656_6_ready : Covers rim565656 (addTurns wave565656_6 wave565656_5_words) :=
  Covers.extend wave565656_5_ready _ (by decide +kernel)

private def wave565656_6_words := addTurns wave565656_6 wave565656_5_words

private def wave565656_7 : List (Exchange 9) :=
  [⟨012023031, 3, 2, [], [021023031, 012323031, 012013031, 012310302]⟩]

private theorem wave565656_7_ready : Covers rim565656 (addTurns wave565656_7 wave565656_6_words) :=
  Covers.extend wave565656_6_ready _ (by decide +kernel)

theorem turns565656 : Covers rim565656 stalls565656 :=
  wave565656_7_ready.select (by decide +kernel)

end Flood

end
end FourColor.Augment.Local.Port.Height
