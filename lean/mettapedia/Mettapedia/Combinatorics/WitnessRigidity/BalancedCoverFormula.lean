import Mettapedia.Combinatorics.WitnessRigidity.BalancedCoverSequence

/-!
# The minimum weighted price for the OR function in all dimensions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
open Finset IntervalBoxes CubePrice
open scoped Classical

variable {U : Type*} [Fintype U] [DecidableEq U]

theorem traces (s n : ℕ) :
    trace s 0 n = series s 2 1 n ∧
    trace s 1 n = (s:ℤ) * series s 0 (s+1) n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [trace,value,series,point]
  | one =>
    constructor <;> norm_num [trace,value,series,point] <;> ring
  | more n h g =>
    rw [shift,shift,g.1,g.2,h.1,h.2,series,series]
    push_cast
    constructor <;> ring

def optimum (s m : ℕ) :=
  if m % 2 = 0 then series s 0 (s+1) m else series s 2 1 m

theorem formula (s : ℕ) (size : 2 ≤ s) :
    IsLeast {q | BlockLift.Weighted (any (U := U)) s q} (optimum s (Fintype.card U)) := by
  let m := Fintype.card U / 2
  by_cases e : Fintype.card U % 2 = 0
  · have c : Fintype.card U = 2*m := by unfold m; omega
    obtain ⟨d,a,g⟩ := even c size
    rw [on_even c,(traces s _).2] at a
    have dEq : d = series s 0 (s+1) (2*m) :=
      Int.ofNat_inj.mp (mul_left_cancel₀ (by omega : (s:ℤ) ≠ 0) a)
    rwa [optimum,ite_eq_left e,c,← dEq]
  have c : Fintype.card U = 2*m+1 := by unfold m; omega
  obtain ⟨d,a,g⟩ := attained c size
  rw [on_odd c,(traces s _).1] at a
  rwa [optimum,ite_eq_right e,c,← Int.ofNat_inj.mp a]

theorem iff_price (s n : ℕ) (size : 2 ≤ s) :
    BlockLift.Weighted (any (U := U)) s n ↔ optimum s (Fintype.card U) ≤ n := by
  have f := formula (U := U) s size
  refine ⟨fun h => f.2 h,fun a => ?_⟩
  obtain ⟨q,C,c,p⟩ := f.1
  exact ⟨q,C,c,p.trans a⟩

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
