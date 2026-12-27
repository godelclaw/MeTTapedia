import MettapediaFourColor.LocalPortFloodTurn

/-!
# Opposite pentagons, the short returns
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

theorem way0120101201 : Reaches shell.Ready (digits 0120101201) := by
  refine one_turn shell 0120101201 1 1
    [(0120101301, 0232323), (0121010201, 0232313)]
    [] (by decide +kernel) ?_
  simp

theorem way0120101202 : Reaches shell.Ready (digits 0120101202) := by
  refine one_turn shell 0120101202 1 2
    [(0120101302, 0232321), (0130101202, 0323231), (1020101212, 1232303)]
    [] (by decide +kernel) ?_
  simp

theorem way0120101203 : Reaches shell.Ready (digits 0120101203) := by
  refine one_turn shell 0120101203 1 2
    [(0120101303, 0232321), (0130101203, 0323231), (1020101213, 0313232)]
    [] (by decide +kernel) ?_
  simp

theorem way0120102101 : Reaches shell.Ready (digits 0120102101) := by
  refine one_turn shell 0120102101 1 1
    [(0120103101, 0232123), (0121012101, 1302032)]
    [] (by decide +kernel) ?_
  simp

theorem way0120103202 : Reaches shell.Ready (digits 0120103202) := by
  refine one_turn shell 0120103202 3 4
    [(0120103101, 0232123), (0120103102, 0232121), (0120130202, 0232131),
     (0120203202, 0231213)]
    [] (by decide +kernel) ?_
  simp

theorem way0120201201 : Reaches shell.Ready (digits 0120201201) := by
  refine one_turn shell 0120201201 1 1
    [(0120201301, 0231323), (0121210201, 1303232), (0130201201, 0321232)]
    [] (by decide +kernel) ?_
  simp

end Flood

end
end FourColor.Augment.Local.Port.Height
