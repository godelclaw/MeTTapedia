import MettapediaFourColor.LocalPortFloodTiePlay55556

/-!
# Short exchanges for the 55566 ring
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

def stalls55566 : List ℕ := [0101201, 0102302]
def stops55566 : List ℕ := [023231, 032132, 023131, 032312]

private def wave55566_0 : List (Exchange 7) :=
  [⟨0101201, 3, 0, [(0201201, 013232), (0131201, 130232), (0131231, 130202)], []⟩,
   ⟨0102302, 2, 0, [(0302302, 012313), (0120302, 023121)], []⟩]

private theorem wave55566_0_ready : Covers Rim55566.shell (addTurns wave55566_0 []) :=
  Covers.extend (no_words _) _ (by decide +kernel)

theorem turns55566 : Covers Rim55566.shell stalls55566 :=
  wave55566_0_ready.select (by decide +kernel)

end Flood

end
end FourColor.Augment.Local.Port.Height
