import MettapediaFourColor.TriangularStripFlux

/-!
# Concatenating literal strip colourings

Both strips use the same complete seam column. The concatenation retains
that field and every vertical, horizontal and diagonal edge. No independent
replacement colours are selected along the interface.
-/
namespace FourColor.TriangularStripConcatenation
open TriangularColourFlux TriangularStripFlux

variable {a b width : ℕ} (left : Colouring a width) (right : Colouring b width)
  (seam : ∀ y ≤ width, left.value a y = right.value 0 y)

def value (x y : ℕ) : Colour := if x ≤ a then left.value x y else right.value (x-a) y

def colouring : Colouring (a + b) width where
  value := value left right
  vertical := by
    intro x hx y hy
    by_cases before : x ≤ a
    · simpa only [value,ite_eq_left before] using left.vertical x before y hy
    · have inside : x-a ≤ b := by omega
      simpa only [value,ite_eq_right before] using right.vertical (x-a) inside y hy
  horizontal := by
    intro x hx y hy
    by_cases before : x < a
    · simp only [value,ite_eq_left (show x ≤ a by omega),ite_eq_left (show x + 1 ≤ a by omega)]
      exact left.horizontal x before y hy
    · by_cases at_seam : x = a
      · subst x
        simp only [value,ite_eq_left (show a ≤ a by omega),ite_eq_right (show ¬a + 1 ≤ a by omega),
          show a + 1-a = 1 by omega]
        rw [seam y hy]
        exact right.horizontal 0 (by omega) y hy
      · simp only [value,ite_eq_right (show ¬x ≤ a by omega),ite_eq_right (show ¬x + 1 ≤ a by omega)]
        rw [show x + 1-a = (x-a) + 1 by omega]
        exact right.horizontal (x-a) (by omega) y hy
  diagonal := by
    intro x hx y hy
    by_cases before : x < a
    · simp only [value,ite_eq_left (show x ≤ a by omega),ite_eq_left (show x + 1 ≤ a by omega)]
      exact left.diagonal x before y hy
    · by_cases at_seam : x = a
      · subst x
        simp only [value,ite_eq_left (show a ≤ a by omega),ite_eq_right (show ¬a + 1 ≤ a by omega),
          show a + 1-a = 1 by omega]
        rw [seam (y + 1) (by omega)]
        exact right.diagonal 0 (by omega) y hy
      · simp only [value,ite_eq_right (show ¬x ≤ a by omega),ite_eq_right (show ¬x + 1 ≤ a by omega)]
        rw [show x + 1-a = (x-a) + 1 by omega]
        exact right.diagonal (x-a) (by omega) y hy

theorem left_value {x y : ℕ} (before : x ≤ a) :
    (colouring left right seam).value x y = left.value x y := by simp [colouring,value,before]

theorem right_value {x y : ℕ} (within : y ≤ width) :
    (colouring left right seam).value (a + x) y = right.value x y := by
  by_cases zero : x = 0
  · subst x
    simp only [colouring,value,Nat.add_zero,ite_eq_left (show a ≤ a by omega)]
    exact seam y within
  · simp [colouring,value,show ¬a + x ≤ a by omega]

end FourColor.TriangularStripConcatenation
