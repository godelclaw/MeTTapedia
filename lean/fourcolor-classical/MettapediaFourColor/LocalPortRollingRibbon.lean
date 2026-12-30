import MettapediaFourColor.LocalPortRollingFrame
import MettapediaFourColor.LocalPortRollingCharts

/-!
# The zigzag with two pentagons at its start and one at its end
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

def start : Frame seed 2 where
  leave := ![2, 3, 4]
  pick := ![0, 1]
  output := ![.inl 0, .inl 1, .inl 2, .inl 3, .inr 0,
    .inr 1, .inl 6, .inl 7, .inl 8]

theorem start_checks : start.Checks := by decide +kernel

def before : Frame move 1 where
  leave := ![0, 1, 2]
  pick := ![3]
  output := ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 4,
    .inl 5, .inl 6, .inl 7, .inr 0]

theorem before_checks : before.Checks := by decide +kernel

def after : Frame move 1 where
  leave := ![1, 2, 3]
  pick := ![0]
  output := ![.inl 9, .inl 8, .inl 7, .inl 6, .inl 5,
    .inr 0, .inl 2, .inl 1, .inl 0]

theorem after_checks : after.Checks := by decide +kernel

def finish : Frame stop 1 where
  leave := ![0, 1, 2]
  pick := ![3]
  output := ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 4,
    .inl 5, .inl 6, .inl 7, .inr 0]

theorem finish_checks : finish.Checks := by decide +kernel

def ribbon : Scheme 9 where
  first := start.side
  body := before.side
  last := finish.side
  count := 1
  exit := after.join

def PeriodFour := ribbon.Test 7 4

end
end FourColor.Augment.Local.Port.Dual.Rolling
