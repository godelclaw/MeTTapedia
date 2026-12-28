import MettapediaFourColor.LocalPortTernaryOpenRow

/-!
# Exposed pentagonal bends at a seven
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

open EvenWheelBoundaryReading

abbrev openBend (d : Index 2 → ℕ) :=
  d 0 = 5 ∧ d 1 = 5 ∧ d 2 = 6 ∧ d 3 = 5 ∧ d 4 = 6 ∧ d 5 = 5 ∨
  d 0 = 5 ∧ d 1 = 6 ∧ d 2 = 5 ∧ d 3 = 6 ∧ d 4 = 5 ∧ d 5 = 5 ∨
  d 0 = 5 ∧ d 1 = 5 ∧ d 2 = 5 ∧ d 3 = 6 ∧ d 4 = 5 ∧ d 5 = 6 ∨
  d 0 = 6 ∧ d 1 = 5 ∧ d 2 = 6 ∧ d 3 = 5 ∧ d 4 = 5 ∧ d 5 = 5

set_option maxRecDepth 32768
set_option Elab.async false

theorem openBend_open {d : Index 2 → ℕ} (h : openBend d) : OpenRow d := by
  rcases h with ⟨a,b,c,d,e,f⟩|⟨a,b,c,d,e,f⟩|⟨a,b,c,d,e,f⟩|⟨a,b,c,d,e,f⟩
  · refine open_by_width 8 ![1,1,2,1,2,1,0] (by decide) (by decide +kernel)
      (by decide +kernel) ?_ (by decide +kernel)
    intro i ne
    fin_cases i <;> first | assumption | exact (ne rfl).elim
  · refine open_by_width 8 ![1,2,1,2,1,1,0] (by decide) (by decide +kernel)
      (by decide +kernel) ?_ (by decide +kernel)
    intro i ne
    fin_cases i <;> first | assumption | exact (ne rfl).elim
  · refine open_by_width 8 ![1,1,1,2,1,2,0] (by decide) (by decide +kernel)
      (by decide +kernel) ?_ (by decide +kernel)
    intro i ne
    fin_cases i <;> first | assumption | exact (ne rfl).elim
  · refine open_by_width 8 ![2,1,2,1,1,1,0] (by decide) (by decide +kernel)
      (by decide +kernel) ?_ (by decide +kernel)
    intro i ne
    fin_cases i <;> first | assumption | exact (ne rfl).elim

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
