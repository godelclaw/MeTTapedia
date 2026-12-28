import MettapediaFourColor.LocalPortTernaryOpenRow

/-!
# Two gaps around exposed sevens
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

theorem check_exposed {n : ℕ} (r : ℕ) {d : Index n → ℕ} (s : ℕ) (f : Index n → ℕ) (pos : 0 < s)
    (ok : ∀ i, i ≠ Arc.last n → 0 < f i) (length : Row.count f (n+4) = s)
    (lengths : ∀ i, i ≠ Arc.last n → d i = f i + 4)
    (test : check (s+1) (sweep (s+1) (exposed (arcLayout s f)) (rounds (s+1) r)) = 0) :
    OpenRow d :=
  ⟨s,arcLayout s f,pos,⟨ok,length,fun _ => rfl⟩,lengths,exposed_repair _ _ test⟩

abbrev twoGaps (d : Index 2 → ℕ) :=
  d 0 = 5 ∧ d 1 = 5 ∧ d 2 = 6 ∧ d 3 = 6 ∧ d 4 = 5 ∧ d 5 = 6 ∨
  d 0 = 6 ∧ d 1 = 5 ∧ d 2 = 6 ∧ d 3 = 6 ∧ d 4 = 5 ∧ d 5 = 5 ∨
  d 0 = 5 ∧ d 1 = 6 ∧ d 2 = 6 ∧ d 3 = 5 ∧ d 4 = 5 ∧ d 5 = 6 ∨
  d 0 = 6 ∧ d 1 = 5 ∧ d 2 = 5 ∧ d 3 = 6 ∧ d 4 = 6 ∧ d 5 = 5

set_option maxRecDepth 32768
set_option Elab.async false

theorem twoGaps_open {d : Index 2 → ℕ} (h : twoGaps d) : OpenRow d := by
  rcases h with ⟨a,b,c,d,e,f⟩|⟨a,b,c,d,e,f⟩|⟨a,b,c,d,e,f⟩|⟨a,b,c,d,e,f⟩
  · refine check_exposed 6 9 ![1,1,2,2,1,2,0] (by decide) (by decide +kernel)
      (by decide +kernel) ?_ (by decide +kernel)
    intro i ne
    fin_cases i <;> first | assumption | exact (ne rfl).elim
  · refine check_exposed 6 9 ![2,1,2,2,1,1,0] (by decide) (by decide +kernel)
      (by decide +kernel) ?_ (by decide +kernel)
    intro i ne
    fin_cases i <;> first | assumption | exact (ne rfl).elim
  · refine check_exposed 6 9 ![1,2,2,1,1,2,0] (by decide) (by decide +kernel)
      (by decide +kernel) ?_ (by decide +kernel)
    intro i ne
    fin_cases i <;> first | assumption | exact (ne rfl).elim
  · refine check_exposed 6 9 ![2,1,1,2,2,1,0] (by decide) (by decide +kernel)
      (by decide +kernel) ?_ (by decide +kernel)
    intro i ne
    fin_cases i <;> first | assumption | exact (ne rfl).elim

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
