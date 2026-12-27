import MettapediaFourColor.LocalPortFloodReturnTurns

/-!
# Intermediate turns for the opposite pair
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

theorem way0121020101 : Reaches shell.Ready (digits 0121020101) := by
  refine one_turn shell 0121020101 3 3
    [(0121010101, 0232323), (0121010201, 0232313), (0121010202, 0232313),
     (0121320101, 1230323)]
    [] (by decide +kernel) ?_
  simp

theorem way0121212301 : Reaches shell.Ready (digits 0121212301) := by
  refine one_turn shell 0121212301 2 6
    [(0121010301, 0232313), (0121210301, 1230323), (0121212101, 1303032),
     (0121212321, 1230303), (2121212321, 1030303)]
    [] (by decide +kernel) ?_
  simp

theorem way0121202301 : Reaches shell.Ready (digits 0121202301) := by
  refine one_turn shell 0121202301 1 3
    [(0120202301, 0231313), (0121302301, 0232313)]
    [0121212301] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact way0121212301

theorem way0121202101 : Reaches shell.Ready (digits 0121202101) := by
  refine one_turn shell 0121202101 2 6
    [(0121202323, 2303101), (2121202121, 2303130)]
    [0121020101, 0121202301] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact way0121020101
  · exact way0121202301

theorem way0120202101 : Reaches shell.Ready (digits 0120202101) := by
  refine one_turn shell 0120202101 1 2
    [(0130202101, 0323132)]
    [0120302101, 0121202101] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact way0120302101
  · exact way0121202101

end Flood

end
end FourColor.Augment.Local.Port.Height
