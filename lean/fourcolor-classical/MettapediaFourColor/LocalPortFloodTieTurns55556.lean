import MettapediaFourColor.LocalPortFloodTieChoice

/-!
# Short exchanges for the 55556 ring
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

def stalls55556 : List ℕ := [010101, 010212, 010232]
def stops55556 : List ℕ := [123203, 023231, 032132, 032312, 023131]

private def wave55556_0 : List (Exchange 6) :=
  [⟨010101, 2, 0, [(030101, 012323), (012101, 120323), (012121, 120303)], []⟩,
   ⟨010212, 1, 2, [(010312, 023123), (010202, 023131)], []⟩,
   ⟨010232, 3, 0, [(020232, 231301), (013232, 230101), (013202, 032131)], []⟩]

private theorem wave55556_0_ready : Covers arcSix (addTurns wave55556_0 []) :=
  Covers.extend (no_words _) _ (by decide +kernel)

theorem turns55556 : Covers arcSix stalls55556 :=
  wave55556_0_ready.select (by decide +kernel)

end Flood

end
end FourColor.Augment.Local.Port.Height
