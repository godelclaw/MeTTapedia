import MettapediaFourColor.StraightPoleReceiptRim

/-!
# The lower estimate needs only three degree ranges on a small rim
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

def leastAt (a : Station) (p y q : ℕ) :=
  rimNet a p (if y = 7 then topSite else if y = 6 then sixSite
    else if p = 7 ∧ q = 7 then otherFive else soleFive) q

def leastSum (a : Station) (f : Index n → ℕ) :=
  ∑ i, leastAt a (f i) (f (i+1)) (f (i+1+1))

def tops (f : Index n → ℕ) : ℕ := ∑ i, if f i = 7 then 1 else 0

abbrev LowRules (f : Index n → ℕ) :=
  (∀ i, f i = 5 → 0 < tops f) ∧
  (∀ i, f i = 5 → f (i+1) = 7 → f (i+1+1) = 5 → 2 ≤ tops f) ∧
  (∀ j, ¬(f (j+1) = 5 ∧ f (j+2) = 5 ∧ f (j+3) = 5))

abbrev Bends (f : Index 1 → ℕ) :=
  ∀ j, f (j+1) = 5 → f (j+4) = 5 →
    ¬((f (j+2) = 5 ∧ f (j+3) = 6) ∨ (f (j+2) = 6 ∧ f (j+3) = 5))

theorem least_at (a p y q : Station) (small : a ≠ topSite)
    (guard : tier p = 7 → tier q = 7 → y ≠ soleFive) :
    leastAt a (tier p) (tier y) (tier q) ≤ rimNet a (tier p) y (tier q) := by
  revert small guard
  cases a <;> cases p <;> cases y <;> cases q <;> decide +kernel

set_option maxRecDepth 16384 in
theorem five_low_check : ∀ a b c d e : Fin 3,
    let f : Index 0 → ℕ := ![a.val+5,b.val+5,c.val+5,d.val+5,e.val+5]
    LowRules f → 0 ≤ leastSum otherFive f ∧ (tops f = 1 → 0 ≤ leastSum soleFive f) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem six_low_check : ∀ a b c d e g : Fin 3,
    let f : Index 1 → ℕ := ![a.val+5,b.val+5,c.val+5,d.val+5,e.val+5,g.val+5]
    LowRules f → Bends f → 0 ≤ leastSum sixSite f := by
  decide +kernel

end
end FourColor.Augment.Local.Straight.Surround
