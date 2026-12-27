import MettapediaFourColor.LocalPortFloodContinue

/-!
# The longest branches of the opposite pair repair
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

theorem way0123102103 : Reaches shell.Ready (digits 0123102103) := by
  refine one_turn shell 0123102103 1 3
    [(0123012103, 1302032), (0123103102, 3202121), (0123103103, 3202121)]
    [] (by decide +kernel) ?_
  simp

theorem way0123202103 : Reaches shell.Ready (digits 0123202103) := by
  refine one_turn shell 0123202103 3 3
    [(0123232103, 2301031)]
    [0120202103, 0123102103] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact way0120202103
  · exact way0123102103

theorem way0123202303 : Reaches shell.Ready (digits 0123202303) := by
  refine one_turn shell 0123202303 2 7
    [(0121202103, 2303131), (0123202323, 2301301), (2123202323, 2301301)]
    [0123202103] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact way0123202103

theorem way0120202303 : Reaches shell.Ready (digits 0120202303) := by
  refine one_turn shell 0120202303 3 2
    [(0120101303, 0232321)]
    [0120102303, 0123202303] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact way0120102303
  · exact way0123202303

theorem way0120203101 : Reaches shell.Ready (digits 0120203101) := by
  refine one_turn shell 0120203101 1 1
    [(0121213101, 1203023)]
    [0120302101, 0121202101] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact way0120302101
  · exact way0121202101

end Flood

end
end FourColor.Augment.Local.Port.Height
