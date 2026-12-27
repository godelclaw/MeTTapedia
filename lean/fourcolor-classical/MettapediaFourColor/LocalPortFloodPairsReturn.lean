import MettapediaFourColor.LocalPortFloodPairs

/-!
# Continuations for a triangle with three hexagons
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
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open Crown (ink)
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

theorem way01201013 : Reaches arcEight.Ready (digits 01201013) := by
  refine one_turn arcEight 01201013 1 1
    [(01201012, 023231)]
    [10201013] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact way10201013

theorem way01201031 : Reaches arcEight.Ready (digits 01201031) := by
  refine one_turn arcEight 01201031 1 1
    [(01210131, 120203)]
    [01201021] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact way01201021

theorem way21202030 : Reaches arcEight.Ready (digits 21202030) := by
  refine one_turn arcEight 21202030 1 0
    [(20202030, 013123), (21302030, 032121), (21303030, 032121),
     (31202030, 023121)]
    [] (by decide +kernel) ?_
  simp

theorem way01202032 : Reaches arcEight.Ready (digits 01202032) := by
  refine one_turn arcEight 01202032 2 0
    [(01202012, 023131)]
    [21202030] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact way21202030

theorem way01202023 : Reaches arcEight.Ready (digits 01202023) := by
  refine one_turn arcEight 01202023 1 1
    [(01212123, 130302), (01302023, 032312)]
    [01202032] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact way01202032

end Flood

end
end FourColor.Augment.Local.Port.Height
