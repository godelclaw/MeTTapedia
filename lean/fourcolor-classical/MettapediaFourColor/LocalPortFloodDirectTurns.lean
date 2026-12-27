import MettapediaFourColor.LocalPortFloodShortTurns

/-!
# First exchanges ending in a direct filling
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
open FourColor.Augment.Local.Port.Wheel.Partition.Rim566566 (shell)
open Crown (ink)
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

theorem way0120202102 : Reaches shell.Ready (digits 0120202102) := by
  refine one_turn shell 0120202102 2 0
    [(0120202302, 0231313), (2120202120, 2031301)]
    [] (by decide +kernel) ?_
  simp

theorem way0120202103 : Reaches shell.Ready (digits 0120202103) := by
  refine one_turn shell 0120202103 1 2
    [(0120302103, 0232131), (0120303103, 0232121), (0121202103, 2303131),
     (0130202103, 0323131)]
    [] (by decide +kernel) ?_
  simp

theorem way0120203102 : Reaches shell.Ready (digits 0120203102) := by
  refine one_turn shell 0120203102 3 4
    [(0120103102, 0232121), (0120203201, 0231213), (0120203202, 0231213),
     (0120230102, 0231231)]
    [] (by decide +kernel) ?_
  simp

theorem way0120203203 : Reaches shell.Ready (digits 0120203203) := by
  refine one_turn shell 0120203203 1 1
    [(0120203202, 0231213), (0130203203, 0321212), (0130303203, 0321212),
     (1020203203, 0313212)]
    [] (by decide +kernel) ?_
  simp

theorem way0120301201 : Reaches shell.Ready (digits 0120301201) := by
  refine one_turn shell 0120301201 1 1
    [(0120301301, 0231323), (0121310201, 0232313), (0130301201, 0321232)]
    [] (by decide +kernel) ?_
  simp

theorem way0120302101 : Reaches shell.Ready (digits 0120302101) := by
  refine one_turn shell 0120302101 2 7
    [(0120102301, 0232313), (0120302103, 0232131), (0120302121, 1232303),
     (0120302301, 0231313)]
    [] (by decide +kernel) ?_
  simp

theorem way0120302303 : Reaches shell.Ready (digits 0120302303) := by
  refine one_turn shell 0120302303 1 1
    [(0120302302, 0231313), (0130202303, 0321312), (0130302303, 0321312),
     (1020302303, 0312312)]
    [] (by decide +kernel) ?_
  simp

end Flood

end
end FourColor.Augment.Local.Port.Height
