import MettapediaFourColor.StraightPoleCoverEntries
import MettapediaFourColor.StraightPoleCentreLow

/-!
# A neighbourhood has the budget of four unconstrained sites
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

open Selection EndCount
open Centre (flag rim_total_for)

variable (h : Guards R) (noTurn : ¬SoleTurn G) (quiet : QuietWings G)
include geo h noTurn quiet

theorem near_cap (a : W) : sumNear G a ≤ 116 * (largeDegree G a : ℤ) := by
  have cmp := Finset.sum_le_sum (s := G.neighborFinset a) fun y _ =>
    site_cap geo h noTurn quiet y
  rw [← Finset.mul_sum] at cmp
  simpa only [sumNear,flag,largeDegree,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero] using cmp

theorem neighbourhood_cap (a : W) : mass G a + sumNear G a ≤ 464 := by
  have cap := near_cap geo h noTurn quiet a
  have cmp (x y z) (ax : G.Adj a x) (xy : G.Adj x y) (xz : G.Adj x z)
      (ay : G.Adj a y) (az : G.Adj a z) (ne : y ≠ z) :=
    middle geo h noTurn quiet ax xy xz ay az ne
  unfold mass sumNear
  unfold sumNear at cap
  split
  next high =>
    have total := rim_total_for (a := a) geo (part G) 24 48 68
      (fun x y z ax xy xz ay az ne => (cmp x y z ax xy xz ay az ne).1 high)
    have := cluster_paid geo h high
    by_cases seven : G.degree a = 7
    · by_cases few : largeDegree G a ≤ 3 <;> omega
    omega
  next low =>
    have total := rim_total_for (a := a) geo (part G) 49 98 67
      (fun x y z ax xy xz ay az ne => (cmp x y z ax xy xz ay az ne).2)
    omega

end Balance

end
end FourColor.Augment.Local.Straight.Surround
