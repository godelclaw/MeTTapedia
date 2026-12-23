import MettapediaFourColor.LocalPortDoubleAnswers

/-!
# A tied neighbour at each end

The middle seam has the colour of the hub and the two
neighbouring seams repeat L and R respectively. Only the
end seams and R itself have unknown colours.
-/
namespace FourColor.Augment.Local.Port.Wheel.Fan.Tie.Double
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink band)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

structure Pinned (w : Word 8) : Prop where
  left : w 7 = ink 1
  middle : w 6 = ink 2
  pin : w 2 = 0
  l : w 1 = w 7
  r : w 3 = w 5
  outer : w 0 ≠ w 7
  inner : w 4 ≠ w 5
  away : w 5 ≠ 0
  edge : w 5 ≠ ink 2

abbrev matchesWord (w : Word 8) (d : ℕ) := ∀ i, w i = digits d i

theorem solve {w : Word 8} (h : Pinned w) : DiskReaches Able w := by
  let v (x y r : Ink) : Word 8 := ![x,ink 1,0,r,y,r,ink 2,ink 1]
  have check : ∀ x y r : Ink, x ≠ ink 1 → y ≠ r → r ≠ 0 → r ≠ ink 2 →
      Simple (v x y r) ∨ matchesWord (v x y r) 21012121 ∨
      matchesWord (v x y r) 31013121 ∨ matchesWord (v x y r) 21032321 := by
    unfold v
    decide +kernel
  have shape : w = v (w 0) (w 4) (w 5) := by
    funext j
    fin_cases j
    · rfl
    · exact h.l.trans h.left
    · exact h.pin
    · exact h.r
    · rfl
    · rfl
    · exact h.middle
    exact h.left
  have ok := check (w 0) (w 4) (w 5) (h.left ▸ h.outer) h.inner h.away h.edge
  rw [← shape] at ok
  rcases ok with f|f|f|f
  · exact @simple w f
  · rw [funext f]
    exact @both
  · rw [funext f]
    exact @neither
  rw [funext f]
  exact @across

end
end FourColor.Augment.Local.Port.Wheel.Fan.Tie.Double
