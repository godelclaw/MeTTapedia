import MettapediaFourColor.LocalPortSevenWords

/-!
# Five pairs and two ways to escape a single opening

Number gaps by the position just before them. The test asks for
one gap at one colour difference. For each opposed return choose
a half of the split and a shared opening. In the two longer cases
one more exchange presents the other word at the same pair.
-/
namespace FourColor.Augment.Local.Port.Dual.Seven
open Mettapedia.GraphTheory.FourColor RimWord Port.Dual.Cycle
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
set_option backward.isDefEq.respectTransparency false

abbrev tandem (w : W) (s : I) := ∃ i, freeAt w i ∧ freeAt w (i+s)

theorem near_left : ask near B 0 (fun w => freeAt w 3 ∨ freeAt w 6) := by
  unfold ask offer Port.Dual.Cycle.freeAt
  decide +kernel

theorem near_right : ask near C 0 (fun w => freeAt w 2 ∨ freeAt w 5) := by
  unfold ask offer Port.Dual.Cycle.freeAt
  decide +kernel

theorem mid_left : ask mid₁ A 1 (fun w => freeAt w 4 ∨ tandem w 1) := by
  unfold ask offer tandem Port.Dual.Cycle.freeAt
  decide +kernel

theorem mid_right : ask mid₂ C 0 (fun w => freeAt w 5 ∨ tandem w 1) := by
  unfold ask offer tandem Port.Dual.Cycle.freeAt
  decide +kernel

theorem mid_turn : ask mid₁ B 2 (fun w => same w mid₂ ∨ ¬Full w) ∧
    ask mid₂ B 2 (fun w => same w mid₁ ∨ ¬Full w) := by
  unfold ask offer Port.Dual.Cycle.freeAt
  decide +kernel

theorem far_left : ask far₁ B 2 (fun w => freeAt w 4 ∨ tandem w 1 ∨ tandem w 2) := by
  unfold ask offer tandem Port.Dual.Cycle.freeAt
  decide +kernel

theorem far_right : ask far₂ B 0 (fun w => freeAt w 6 ∨ tandem w 1 ∨ tandem w 2) := by
  unfold ask offer tandem Port.Dual.Cycle.freeAt
  decide +kernel

theorem far_turn : ask far₁ C 3 (fun w => same w far₂ ∨ ¬Full w) ∧
    ask far₂ C 3 (fun w => same w far₁ ∨ ¬Full w) := by
  unfold ask offer Port.Dual.Cycle.freeAt
  decide +kernel

theorem odd_step : ask odd₁ B 0 (fun w => tandem w 3) ∧
    ask odd₂ B 0 (fun w => tandem w 3) := by
  unfold ask offer tandem Port.Dual.Cycle.freeAt
  decide +kernel

theorem arm_step : ask arm₁ C 6 (fun w => same w loop ∨ tandem w 2) ∧
    ask arm₂ B 6 (fun w => same w loop ∨ tandem w 2) := by
  unfold ask offer tandem Port.Dual.Cycle.freeAt
  decide +kernel

theorem loop_step : ask loop C 6 (fun w => same w arm₁ ∨ tandem w 1) ∧
    ask loop B 6 (fun w => same w arm₂ ∨ tandem w 1) := by
  unfold ask offer tandem Port.Dual.Cycle.freeAt
  decide +kernel

end FourColor.Augment.Local.Port.Dual.Seven
