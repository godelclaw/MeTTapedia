import MettapediaFourColor.LocalPortRollingAcross

/-!
# The three small rotation charts
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

open Wheel.Parallel Wheel.Parallel.Plate

abbrev seed : Plate where
  n := 5
  k := 9
  long := by decide
  row := ![[8, 2, 1, 10, 9],
    [10, 0, 2, 3, 11],
    [4, 3, 1, 0, 8, 7],
    [11, 1, 2, 4, 13, 12],
    [13, 3, 2, 7, 6, 5]]
  positive := by intro c; fin_cases c <;> decide

theorem seed_ready : Ready seed :=
  ⟨by decide +kernel,
    Junction.connectedVia seed 2 (by decide +kernel),
    by decide +kernel,
    Junction.connectedVia seed.back (2 : Fin 5) (by decide +kernel),
    by unfold mirrors; decide +kernel⟩

theorem seed_grow : seed.grows [2] [0, 1, 3, 4] = true := by decide +kernel

abbrev move : Plate where
  n := 4
  k := 10
  long := by decide
  row := ![[6, 2, 1, 9, 8, 7],
    [9, 0, 2, 3, 11, 10],
    [3, 1, 0, 6, 5, 4],
    [11, 1, 2, 4, 13, 12]]
  positive := by intro c; fin_cases c <;> decide

theorem move_ready : Ready move :=
  ⟨by decide +kernel,
    Junction.connectedVia move 2 (by decide +kernel),
    by decide +kernel,
    Junction.connectedVia move.back (2 : Fin 4) (by decide +kernel),
    by unfold mirrors; decide +kernel⟩

theorem move_grow : move.grows [2] [0, 1, 3] = true := by decide +kernel

abbrev stop : Plate where
  n := 4
  k := 9
  long := by decide
  row := ![[6, 2, 1, 9, 8, 7],
    [9, 0, 2, 3, 11, 10],
    [3, 1, 0, 6, 5, 4],
    [11, 1, 2, 4, 12]]
  positive := by intro c; fin_cases c <;> decide

theorem stop_ready : Ready stop :=
  ⟨by decide +kernel,
    Junction.connectedVia stop 2 (by decide +kernel),
    by decide +kernel,
    Junction.connectedVia stop.back (2 : Fin 4) (by decide +kernel),
    by unfold mirrors; decide +kernel⟩

theorem stop_grow : stop.grows [2] [0, 1, 3] = true := by decide +kernel


end
end FourColor.Augment.Local.Port.Dual.Rolling
