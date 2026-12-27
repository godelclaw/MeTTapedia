import MettapediaFourColor.LocalPortFloodTiePlay56566

/-!
# Short exchanges for the 56556 ring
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

def stalls56556 : List ℕ := [0121031, 0121032, 0123012, 0123021, 0123031, 0101012,
      0102013, 0102021, 0102031]
def stops56556 : List ℕ := [120323, 130232, 023213, 023231, 230131, 320121, 023123, 023131, 023121]

private def wave56556_0 : List (Exchange 7) :=
  [⟨0101012, 2, 0, [(0301012, 012323), (0121012, 120323), (0121212, 120303)], []⟩,
   ⟨0102031, 3, 3, [(0201031, 013212), (0101031, 032312), (0102301, 023123)], []⟩,
   ⟨0121031, 2, 0, [(0321031, 310212), (0101031, 032312), (0101231, 032312)], []⟩]

private theorem wave56556_0_ready : Covers Rim56556.shell (addTurns wave56556_0 []) :=
  Covers.extend (no_words _) _ (by decide +kernel)

private def wave56556_0_words := addTurns wave56556_0 []

private def wave56556_1 : List (Exchange 7) :=
  [⟨0121032, 2, 2, [(0101032, 032321), (0123032, 320121), (0121232, 230301)], []⟩,
   ⟨0123021, 2, 0, [(0323021, 021213), (0321021, 210313), (0103201, 032132)], []⟩,
   ⟨0123031, 3, 0, [(0213031, 310212), (0120301, 023123)], []⟩]

private theorem wave56556_1_ready :
    Covers Rim56556.shell (addTurns wave56556_1 wave56556_0_words) :=
  Covers.extend wave56556_0_ready _ (by decide +kernel)

private def wave56556_1_words := addTurns wave56556_1 wave56556_0_words

private def wave56556_2 : List (Exchange 7) :=
  [⟨0102103, 2, 0, [(0302103, 021321), (0120103, 023231), (0120123, 023231)], []⟩,
   ⟨0132021, 2, 0, [(0312021, 210313), (0130201, 032132)], []⟩]

private theorem wave56556_2_ready :
    Covers Rim56556.shell (addTurns wave56556_2 wave56556_1_words) :=
  Covers.extend wave56556_1_ready _ (by decide +kernel)

private def wave56556_2_words := addTurns wave56556_2 wave56556_1_words

private def wave56556_3 : List (Exchange 7) :=
  [⟨0102013, 1, 2, [(0103013, 032132)], [0102103]⟩,
   ⟨0102021, 3, 2, [(0232021, 210313), (0101021, 023213), (0101312, 123023)], [0132021]⟩,
   ⟨0123012, 3, 4, [(0120312, 023123)], [0123021]⟩]

private theorem wave56556_3_ready :
    Covers Rim56556.shell (addTurns wave56556_3 wave56556_2_words) :=
  Covers.extend wave56556_2_ready _ (by decide +kernel)

theorem turns56556 : Covers Rim56556.shell stalls56556 :=
  wave56556_3_ready.select (by decide +kernel)

end Flood

end
end FourColor.Augment.Local.Port.Height
