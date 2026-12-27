import MettapediaFourColor.LocalPortFloodThirdReuse

/-!
# One exchange suffices for the two remaining rim layouts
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


def stalls566555 : List ℕ := [01201023, 01201032, 01202021, 01202023, 01202031, 01203023]
def stops566555 : List ℕ := [0231213, 0231231, 0231321, 0232123, 0232321, 1232303]

private def once566555 : List (Exchange 8) :=
  [⟨01201023, 3, 0, [(02101023, 0132312), (01231023, 1302302), (01231323, 3202101)], []⟩,
   ⟨01201032, 3, 3, [(01231032, 3202101), (01202032, 0231213), (01201302, 0232131)], []⟩,
   ⟨01202021, 1, 1, [(01302021, 0323132), (01313021, 1202303), (01212121, 1230303)], []⟩,
   ⟨01202023, 1, 2, [(01302023, 0321312), (01212023, 2303101), (01213123, 1302302),
      (01203032, 0231213)], []⟩,
   ⟨01202031, 1, 1, [(01302031, 1323202), (01212031, 1203203), (01212131, 1203023)], []⟩,
   ⟨01203023, 3, 0, [(02103023, 0131312), (01230323, 3202101)], []⟩]

theorem turns566555 : Covers rim566555 stalls566555 :=
  (Covers.extend (no_words _) once566555 (by decide +kernel)).select (by decide +kernel)

def stalls566655 : List ℕ := [012020301, 012020303]
def stops566655 : List ℕ := [0231213, 0231313, 0231321, 0231323, 0232121, 0232123, 0232131,
  0232313, 0232321, 0232323]

private def once566655 : List (Exchange 9) :=
  [⟨012020301, 1, 1, [(013020301, 0321232), (012120301, 1303232), (012121301, 1303232)], []⟩,
   ⟨012020303, 1, 1, [(013020303, 0321212), (013030303, 0321212), (013030203, 0321312),
      (012121313, 1303202)], []⟩]

theorem turns566655 : Covers rim566655 stalls566655 :=
  (Covers.extend (no_words _) once566655 (by decide +kernel)).select (by decide +kernel)

end Flood

end
end FourColor.Augment.Local.Port.Height
