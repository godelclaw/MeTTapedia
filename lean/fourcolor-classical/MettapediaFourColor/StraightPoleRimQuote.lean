import MettapediaFourColor.StraightPoleOverForty
import MettapediaFourColor.LocalPortTernaryOpenBend
import MettapediaFourColor.LocalPortTernaryOffsetEight

/-!
# A weighted sum of the two balances, read from degrees
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

variable {n : ℕ}


open Station

def leastStation (l y r : ℕ) : Station :=
  if y = 7 then topSite else if y = 6 then sixSite
  else if l = 7 ∨ r = 7 ∨ (l ≠ 6 ∧ r ≠ 6) then otherFive else soleFive

def quoteAt (l y r : ℕ) : ℤ :=
  let u := leastStation l y r
  5 * nominal u + 4 * rimNet topSite l u r

def rimQuote (f : Index n → ℕ) : ℤ :=
  ∑ i, quoteAt (f i) (f (i+1)) (f (i+1+1))

theorem quote_le (l y r : Station)
    (low : y = soleFive → tier l ≠ 7 ∧ tier r ≠ 7)
    (hex : y = soleFive → l = sixSite ∨ r = sixSite) :
    quoteAt (tier l) (tier y) (tier r) ≤
      5 * nominal y + 4 * rimNet topSite (tier l) y (tier r) := by
  revert low hex
  cases l <;> cases y <;> cases r <;> decide +kernel

abbrev quadSeven (f : Index 2 → ℕ) :=
  ∃ j, ∀ i : Index 2, 1 ≤ i.val → i.val ≤ 4 → f (j+i) = 5

set_option maxRecDepth 8192 in
theorem seven_quote : ∀ a b c d e f : Bool,
    let g : Index 2 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,readFlag e,readFlag f,7]
    rimQuote g < 215 → cornerSeven g ∨ openBend g ∨ quadSeven g := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem eight_quote : ∀ a b c d e f g h : Bool,
    let w : Index 3 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,readFlag h]
    rimQuote w < 215 → Marks mirrorEight w ∨ Marks splitEight w ∨
      Marks alternatingEight w ∨ Marks offsetEight w := by
  decide +kernel

end
end FourColor.Augment.Local.Straight.Surround
