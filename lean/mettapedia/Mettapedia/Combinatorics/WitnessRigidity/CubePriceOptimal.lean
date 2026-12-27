import Mettapedia.Combinatorics.WitnessRigidity.CubePriceSum
import Mettapedia.Combinatorics.WitnessRigidity.IntervalBoxesShort

/-!
# Every partition with equally many stars and zeros is optimal at all integer prices above one
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubePrice
open Finset IntervalBoxes
open scoped Classical

variable {U B : Type*} [Fintype U] [DecidableEq U] [Fintype B]

def Balanced (c : Cube U) : Prop := free c = zeros c

theorem dual {s : ℕ} (size : 2 ≤ s) {F : (U → Bool) → Prop}
    {C : B → Cube U} (h : DisjointCover F C) : integral (s : ℤ) 0 F ≤ price C s := by
  rw [identity _ _ h,polynomial]
  push_cast
  exact sum_le_sum fun b _ => bound (by exact_mod_cast size) _ _

theorem tight (s : ℕ) {F : (U → Bool) → Prop}
    {C : B → Cube U} (h : DisjointCover F C) (a : ∀ b, Balanced (C b)) :
    integral (s : ℤ) 0 F = price C s := by
  rw [identity _ _ h,polynomial]
  push_cast
  refine sum_congr rfl fun b _ => ?_
  rw [measure,Nat.add_zero,show free (C b) = _ from a b,balanced]
  rfl

theorem minimum {s : ℕ} (size : 2 ≤ s) {F : (U → Bool) → Prop}
    {C : B → Cube U} (h : DisjointCover F C) (a : ∀ b, Balanced (C b)) :
    IsLeast {n | BlockLift.Weighted F s n} (price C s) := by
  refine ⟨BlockLift.relabel h le_rfl,?_⟩
  rintro n ⟨m,D,d,p⟩
  have t := dual size d
  rw [tight s h a] at t
  exact (Int.ofNat_le.mp t).trans p

theorem three (s : ℕ) (size : 2 ≤ s) :
    IsLeast {n | BlockLift.Weighted (any (U := Fin 3)) s n} (3*s+1) := by
  rw [← cycle_price]
  apply minimum size cycle_ok
  unfold Balanced free zeros
  decide +kernel

theorem five_optimal (s : ℕ) (size : 2 ≤ s) :
    IsLeast {n | BlockLift.Weighted (any (U := Fin 5)) s n} (5*s^2+5*s+1) := by
  rw [← five_price]
  apply minimum size five_ok
  unfold Balanced free zeros
  decide +kernel

end Mettapedia.Combinatorics.WitnessRigidity.CubePrice
