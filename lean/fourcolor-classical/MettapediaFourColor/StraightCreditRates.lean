import MettapediaFourColor.StraightCoinAdjacent
import MettapediaFourColor.StraightCoinApart

/-!
# Charging at most one private fee to a pair of fives
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R)

open Port.Wheel Parallel Ternary
namespace Credit

def charge : Account :=
  ⟨57, ⟨29,29,29,29,29,29⟩, ⟨29,21,22,6,21,13⟩,
    ⟨29,21,9,14,12,24⟩, ⟨0,7,14,0,21,16⟩, 12⟩

theorem reads : charge.Reads := by
  intro l y r
  cases l <;> cases y <;> cases r <;> decide +kernel

theorem ceiling : ∀ l y r : Station, charge.onRim topSite (tier l) y (tier r) ≤
    29 - (if tier y = 7 then 29 else 0) := by
  intro l y r
  cases l <;> cases y <;> cases r <;> decide +kernel

set_option maxRecDepth 32768 in
theorem low : charge.Low := by
  constructor <;> decide +kernel

/-- A bound depending only on the number of large neighbours.
Making it decreasing allows any surviving subset of large vertices. -/
def allowance (k : ℕ) : ℤ :=
  if k < 2 then 62 else if k = 2 then 60 else if k = 3 then 40 else if k = 4 then 16 else 0

theorem allowance_anti : Antitone allowance := by
  intro i j h
  unfold allowance
  split_ifs <;> omega

theorem allowance_max (k : ℕ) : allowance k ≤ 62 :=
  (allowance_anti (Nat.zero_le k)).trans_eq (by decide)

set_option maxRecDepth 32768
set_option Elab.async false

/-- Use the shared fee at j and the usual upper bound everywhere else. -/
def shared (f : Index 2 → ℕ) (j : Index 2) :=
  ∑ i, if i+1 = j then charge.onRim topSite (f i) otherFive (f (i+1+1))
       else charge.estimate (f i) (f (i+1)) (f (i+1+1))

include geo in
theorem when_shared (safe : Guards R) (d : G.Dart) (num : G.degree d.fst = 7)
    (j : Index 2) (five : rowTier R d j = 5)
    (more : station G (places R d j) ≠ soleFive) :
    charge.net G d.fst ≤ shared (rowTier R d) j := by
  have high : 7 ≤ G.degree d.fst := num.ge
  rw [Account.net_high geo charge safe d (n := 2) num high]
  apply Finset.sum_le_sum
  intro i _
  split
  next eq =>
    have type : station G (places R d j) = otherFive := by
      unfold rowTier at five
      generalize station G (places R d j) = y at *
      cases y <;> first | rfl | contradiction
    rw [eq,type]
  exact Account.high_on_rim geo charge reads safe d num high i

end Credit

end
end FourColor.Augment.Local.Straight.Surround.Pay
