import MettapediaFourColor.LocalPortFloodAxialTest

/-!
# Joint exchanges opposite the large face on 565656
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


def axialWait565656 : List ℕ := [012010203, 012010301, 012010302, 012010303, 012020203, 012020301,
  012020302, 012020303, 012030101, 012030201]
def axialEnds565656 : List ℕ := [0231213, 0231231, 0231313, 0231321, 0231323, 0232121,
      0232131, 0232313,
  0232321, 0232323]

private def stage565656_0 : List (Exchange 9) :=
  [⟨012010203, 3, 6, [(012313203, 1302032), (012020103, 0231321), (012010103, 0232321)], []⟩,
   ⟨012010301, 2, 4, [(032030301, 0212123), (012030301, 0231213), (012012301, 1232023), (012010101,
      0232323), (012010103, 0232321)], []⟩,
   ⟨012010302, 2, 4, [(032030302, 0212121), (012030302, 0231213), (012012302, 1232023)], []⟩,
   ⟨012020203, 3, 6, [(012323203, 2301031), (012010103, 0232321), (012020103, 0231321)], []⟩,
   ⟨012020302, 1, 1, [(013020302, 0323121), (013130302, 3202121), (012121302, 1203023),
      (012121312, 1203023)], []⟩]

private theorem stage565656_0_ready :
    Covers rim565656 (addTurns stage565656_0 []) :=
  Covers.extend (no_words _) _ (by decide +kernel)

private def stage565656_0_words := addTurns stage565656_0 []

private def stage565656_1 : List (Exchange 9) :=
  [⟨012030101, 2, 5, [(032010101, 0212323), (012010101, 0232323), (012032101, 1232023), (012030301,
      0231213), (012030303, 0232121)], []⟩,
   ⟨012120103, 3, 6, [(012123103, 1303032), (012120203, 2303131)], []⟩,
   ⟨031202023, 2, 7, [(031020203, 0121312), (031202021, 2101313)], []⟩]

private theorem stage565656_1_ready :
    Covers rim565656 (addTurns stage565656_1 stage565656_0_words) :=
  Covers.extend stage565656_0_ready _ (by decide +kernel)

private def stage565656_1_words := addTurns stage565656_1 stage565656_0_words

private def stage565656_2 : List (Exchange 9) :=
  [⟨012010303, 1, 8, [(012101313, 1303202), (012010202, 0232313)], [012010302]⟩,
   ⟨012120303, 2, 5, [(010102303, 0232121), (012102303, 0232121),
      (012120323, 2303101)], [012120103]⟩,
   ⟨030212023, 1, 4, [(030202023, 0213131), (030213023, 0213231),
      (030213132, 3210201)], [031202023]⟩]

private theorem stage565656_2_ready :
    Covers rim565656 (addTurns stage565656_2 stage565656_1_words) :=
  Covers.extend stage565656_1_ready _ (by decide +kernel)

private def stage565656_2_words := addTurns stage565656_2 stage565656_1_words

private def stage565656_3 : List (Exchange 9) :=
  [⟨012020303, 1, 3, [(013020303, 0323121), (012030303, 0232121), (012030203, 0232131), (012030202,
      0232131)], [012120303]⟩,
   ⟨012030201, 2, 8, [(012030203, 0232131)], [030212023, 012010203]⟩]

private theorem stage565656_3_ready :
    Covers rim565656 (addTurns stage565656_3 stage565656_2_words) :=
  Covers.extend stage565656_2_ready _ (by decide +kernel)

private def stage565656_3_words := addTurns stage565656_3 stage565656_2_words

private def stage565656_4 : List (Exchange 9) :=
  [⟨012020301, 1, 6, [(012121301, 1203023), (012020201, 0231313)], [012030201]⟩]

private theorem stage565656_4_ready :
    Covers rim565656 (addTurns stage565656_4 stage565656_3_words) :=
  Covers.extend stage565656_3_ready _ (by decide +kernel)

theorem axisTurns565656 : Covers rim565656 axialWait565656 :=
  stage565656_4_ready.select (by decide +kernel)

end Flood

end
end FourColor.Augment.Local.Port.Height
