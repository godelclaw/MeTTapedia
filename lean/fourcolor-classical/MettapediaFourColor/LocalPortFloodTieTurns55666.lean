import MettapediaFourColor.LocalPortFloodTiePlay56556

/-!
# Short exchanges for the 55666 ring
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

def stalls55666 : List ℕ := [01210103, 01210201, 01210202, 01210203, 01210303, 01230201, 01010101]
def stops55666 : List ℕ := [120323, 023123, 023121, 023131, 023231, 023213, 032132]

private def wave55666_0 : List (Exchange 8) :=
  [⟨01010101, 2, 2, [(01210101, 120323), (01030101, 023123), (01030301, 023123),
      (01030303, 023121)], []⟩,
   ⟨01210103, 2, 2, [(01010103, 023231), (01230103, 023121), (01230303, 023121),
      (01212123, 230301)], []⟩,
   ⟨01210202, 2, 0, [(03210202, 021313), (01010202, 023213)], []⟩]

private theorem wave55666_0_ready : Covers rim55666 (addTurns wave55666_0 []) :=
  Covers.extend (no_words _) _ (by decide +kernel)

private def wave55666_0_words := addTurns wave55666_0 []

private def wave55666_1 : List (Exchange 8) :=
  [⟨01210303, 2, 2, [(01010303, 032312), (01230303, 023121), (01230103, 023121),
      (01212323, 230301)], []⟩,
   ⟨01032121, 2, 6, [(01230101, 023123), (01030101, 023123), (01032101, 032132),
      (01032123, 023131)], []⟩,
   ⟨02120101, 1, 0, [(03120101, 012323), (02020101, 013123)], []⟩]

private theorem wave55666_1_ready : Covers rim55666 (addTurns wave55666_1 wave55666_0_words) :=
  Covers.extend wave55666_0_ready _ (by decide +kernel)

private def wave55666_1_words := addTurns wave55666_1 wave55666_0_words

private def wave55666_2 : List (Exchange 8) :=
  [⟨01210203, 1, 7, [(01201213, 130302), (01210302, 120323)], [01210202]⟩,
   ⟨01012121, 2, 2, [(01212121, 120303), (01030321, 023213), (01030301, 023123),
      (01030303, 023121)], [01032121]⟩,
   ⟨02102101, 2, 4, [(02102301, 210313), (02102121, 210303)], [02120101]⟩]

private theorem wave55666_2_ready : Covers rim55666 (addTurns wave55666_2 wave55666_1_words) :=
  Covers.extend wave55666_1_ready _ (by decide +kernel)

private def wave55666_2_words := addTurns wave55666_2 wave55666_1_words

private def wave55666_3 : List (Exchange 8) :=
  [⟨01012021, 1, 3, [(01013021, 023213)], [01012121]⟩,
   ⟨01231201, 3, 0, [(02131201, 013232), (01201231, 130302)], [02102101]⟩]

private theorem wave55666_3_ready : Covers rim55666 (addTurns wave55666_3 wave55666_2_words) :=
  Covers.extend wave55666_2_ready _ (by decide +kernel)

private def wave55666_3_words := addTurns wave55666_3 wave55666_2_words

private def wave55666_4 : List (Exchange 8) :=
  [⟨01210201, 2, 7, [(01230203, 023131)], [01012021, 01210203]⟩,
   ⟨01230201, 1, 1, [(01320201, 032132)], [01231201]⟩]

private theorem wave55666_4_ready : Covers rim55666 (addTurns wave55666_4 wave55666_3_words) :=
  Covers.extend wave55666_3_ready _ (by decide +kernel)

theorem turns55666 : Covers rim55666 stalls55666 :=
  wave55666_4_ready.select (by decide +kernel)

end Flood

end
end FourColor.Augment.Local.Port.Height
