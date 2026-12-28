import MettapediaFourColor.StraightPoleCyclicFee
import MettapediaFourColor.StraightPoleEquality

/-!
# An upper bound from five consecutive degree tags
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

open EndCount

def readHigh (l y r : ℕ) := onRim topSite l (leastStation l y r) r

def atSeven (ll l y r rr : ℕ) :=
  if y = 5 ∧ (ll = 5 ∨ rr = 5) then onRim topSite l otherFive r
  else readHigh l y r

def simpleHigh (w : Index n → ℕ) :=
  ∑ i, readHigh (w i) (w (i+1)) (w (i+1+1))

def tips (w : Index n → ℕ) (i : Index n) : ℕ :=
  if w i = 5 ∧ w (i+1) = 7 ∧ w (i+1+1) = 5 then 1 else 0

def facing (w : Index n → ℕ) := simpleHigh w + 6 * (∑ i, tips w i : ℕ)

def sevenBill (w : Index 2 → ℕ) : ℤ :=
  let f := fun i => decide (w i = 5)
  (∑ i, atSeven (w (i-1)) (w i) (w (i+1)) (w (i+1+1)) (w (i+1+1+1))) +
    6 * (∑ i, entering f i : ℕ) - 6 * (∑ i, leaving f i : ℕ)

theorem take_high (l y r : Station)
    (low : y = soleFive → tier l ≠ 7 ∧ tier r ≠ 7)
    (hex : y = soleFive → l = sixSite ∨ r = sixSite) :
    onRim topSite (tier l) y (tier r) ≤ readHigh (tier l) (tier y) (tier r) := by
  revert low hex
  cases l <;> cases y <;> cases r <;> decide +kernel

include geo in
theorem high_on_rim (h : Guards R) (d : G.Dart) (num : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst) (i : Index n) :
    onRim topSite (rowTier R d i) (station G (places R d (i+1))) (rowTier R d (i+1+1)) ≤
      readHigh (rowTier R d i) (rowTier R d (i+1)) (rowTier R d (i+1+1)) := by
  refine take_high _ _ _ ?_ (private_flanks geo d num h high i)

  intro one
  have single := (sole_iff.mp one).2.2
  have low {x} (ax : G.Adj d.fst x) (e : G.Adj (places R d (i+1)) x) :
      tier (station G x) ≠ 7 :=
    fun u => single ⟨_,_,ax.ne,(petal_adjacent R d _).symm,high,e,
      (tier_of (geo.minimum_degree _)).2.2.mp u⟩
  exact ⟨low (petal_adjacent R d _) (places_adj geo d num i).symm,
    low (petal_adjacent R d _) (places_adj geo d num (i+1))⟩

end Balance

end
end FourColor.Augment.Local.Straight.Surround
