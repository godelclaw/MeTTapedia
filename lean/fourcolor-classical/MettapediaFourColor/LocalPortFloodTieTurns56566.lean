import MettapediaFourColor.LocalPortFloodTiePlay55566

/-!
# Short exchanges for the 56566 ring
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

def stalls56566 : List ℕ := [01201201, 01201301, 01201302, 01201303, 01202101,
      01202301, 01202302, 01202303, 01203203]
def stops56566 : List ℕ := [023231, 023131, 023123, 023121, 023213]

private def wave56566_0 : List (Exchange 8) :=
  [⟨01201201, 3, 0, [(02101201, 013232), (01231201, 130232), (01231231, 130202)], []⟩,
   ⟨01201301, 2, 3, [(01021301, 123023), (01203101, 023123), (01201321, 123203)], []⟩,
   ⟨01201302, 2, 0, [(03201302, 021321), (01021302, 123023)], []⟩]

private theorem wave56566_0_ready : Covers Rim56566.shell (addTurns wave56566_0 []) :=
  Covers.extend (no_words _) _ (by decide +kernel)

private def wave56566_0_words := addTurns wave56566_0 []

private def wave56566_1 : List (Exchange 8) :=
  [⟨01202302, 2, 0, [(03202302, 021313), (01020302, 023121)], []⟩,
   ⟨01203203, 3, 0, [(02103203, 013212), (01230203, 130232)], []⟩,
   ⟨01210303, 2, 2, [(01010303, 032312), (01230303, 320121), (01230103, 130232),
      (01212323, 230301)], []⟩]

private theorem wave56566_1_ready :
    Covers Rim56566.shell (addTurns wave56566_1 wave56566_0_words) :=
  Covers.extend wave56566_0_ready _ (by decide +kernel)

private def wave56566_1_words := addTurns wave56566_1 wave56566_0_words

private def wave56566_2 : List (Exchange 8) :=
  [⟨01212301, 2, 0, [(03212301, 210313), (01012301, 032312), (01010301, 023213),
      (01010321, 023213)], []⟩]

private theorem wave56566_2_ready :
    Covers Rim56566.shell (addTurns wave56566_2 wave56566_1_words) :=
  Covers.extend wave56566_1_ready _ (by decide +kernel)

private def wave56566_2_words := addTurns wave56566_2 wave56566_1_words

private def wave56566_3 : List (Exchange 8) :=
  [⟨01201303, 1, 2, [(01301303, 032321), (01201203, 023231), (01201202, 023231)], [01210303]⟩,
   ⟨01202301, 1, 1, [(01302301, 032312)], [01212301]⟩,
   ⟨01202303, 1, 7, [(01212313, 130302), (01203202, 023213)], [01202302]⟩]

private theorem wave56566_3_ready :
    Covers Rim56566.shell (addTurns wave56566_3 wave56566_2_words) :=
  Covers.extend wave56566_2_ready _ (by decide +kernel)

private def wave56566_3_words := addTurns wave56566_3 wave56566_2_words

private def wave56566_4 : List (Exchange 8) :=
  [⟨01202101, 2, 4, [(01020101, 023123)], [01202301, 01202303]⟩]

private theorem wave56566_4_ready :
    Covers Rim56566.shell (addTurns wave56566_4 wave56566_3_words) :=
  Covers.extend wave56566_3_ready _ (by decide +kernel)

theorem turns56566 : Covers Rim56566.shell stalls56566 :=
  wave56566_4_ready.select (by decide +kernel)

end Flood

end
end FourColor.Augment.Local.Port.Height
