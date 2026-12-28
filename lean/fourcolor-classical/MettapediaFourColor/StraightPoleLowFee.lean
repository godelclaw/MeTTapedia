import MettapediaFourColor.StraightPoleLocalFee

/-!
# Checking the two low degree inequalities
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

namespace Balance
open Station
open scoped Classical
variable {n : ℕ}

def guess (p : ℕ) : Station :=
  if p = 7 then topSite else if p = 6 then sixSite else soleFive

def quote (a : Station) (f : Index n → ℕ) (i : Index n) :=
  onRim a (f i) (guess (f (i+1))) (f (i+1+1))

def possibleBare (f : Index 1 → ℕ) (i : Index 1) : ℤ :=
  if f (i+1) = 5 ∧ f i = 6 ∧ f (i+1+1) = 6 ∧ f (i-1) ≠ 5 ∧ f (i+1+1+1) ≠ 5
    then 18 else 0

def kind (f : Index 0 → ℕ) : Station := if tops f = 1 then soleFive else otherFive

theorem quote_max (a p y q : Station) (small : a ≠ topSite)
    (guard : tier p = 7 → tier q = 7 → y ≠ soleFive) :
    onRim a (tier p) y (tier q) ≤ onRim a (tier p) (guess (tier y)) (tier q) := by
  revert small guard
  cases a <;> cases p <;> cases y <;> cases q <;> decide +kernel

set_option maxRecDepth 32768 in
theorem five_check : ∀ a b c d e : Fin 3,
    let f : Index 0 → ℕ := ![a.val+5,b.val+5,c.val+5,d.val+5,e.val+5]
    LowRules f → Across f →
    (∑ i, (quote (kind f) f i - if tops f = 0 then 18 else 0)) ≤ -88 := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem six_check : ∀ a b c d e g : Fin 3,
    let f : Index 1 → ℕ := ![a.val+5,b.val+5,c.val+5,d.val+5,e.val+5,g.val+5]
    LowRules f → Bends f → Opposed f →
    (∑ i, (quote sixSite f i + possibleBare f i)) ≤ 0 := by
  decide +kernel

end Balance

end
end FourColor.Augment.Local.Straight.Surround
