import MettapediaFourColor.LocalPortFloodDirectTurns

/-!
# Returning from two successive cuts on one exterior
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

theorem way0120102303 : Reaches shell.Ready (digits 0120102303) := by
  refine one_turn shell 0120102303 1 1
    [(0120102302, 0232313), (1020102303, 0312312)]
    [0120103202] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact way0120103202

theorem way0121013201 : Reaches shell.Ready (digits 0121013201) := by
  refine one_turn shell 0121013201 3 6
    [(0121010201, 0232313), (0121013101, 1202023), (0121013231, 1303202),
     (0121310201, 0232313)]
    [] (by decide +kernel) ?_
  simp

theorem way0120103201 : Reaches shell.Ready (digits 0120103201) := by
  refine one_turn shell 0120103201 1 1
    [(0130103201, 0323212)]
    [0121013201] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact way0121013201

theorem way0120103203 : Reaches shell.Ready (digits 0120103203) := by
  refine one_turn shell 0120103203 1 1
    [(0130103203, 0323212), (1020103203, 0313212)]
    [0120103202] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact way0120103202

theorem way0120203103 : Reaches shell.Ready (digits 0120203103) := by
  refine one_turn shell 0120203103 3 4
    [(0120103103, 0232121), (0120230103, 0231231)]
    [0120203203] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact way0120203203

theorem way3120303230 : Reaches shell.Ready (digits 3120303230) := by
  refine one_turn shell 3120303230 1 1
    [(3020303230, 0131212), (3020303231, 0131212), (3121303230, 3202101),
     (3130303230, 3021201)]
    [] (by decide +kernel) ?_
  simp

theorem way0120303203 : Reaches shell.Ready (digits 0120303203) := by
  refine one_turn shell 0120303203 3 0
    [(0120303103, 0232121)]
    [3120303230] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact way3120303230

end Flood

end
end FourColor.Augment.Local.Port.Height
