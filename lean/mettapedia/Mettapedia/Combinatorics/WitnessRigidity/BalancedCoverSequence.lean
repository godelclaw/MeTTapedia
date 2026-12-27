import Mettapedia.Combinatorics.WitnessRigidity.BalancedCoverEven

/-!
# A two-term recurrence for the optimum
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
open Finset IntervalBoxes CubePrice
open scoped Classical

variable {U : Type*} [Fintype U] [DecidableEq U]

theorem any_integral (k : ℤ) (r : ℕ) :
    integral k r (any (U := U)) =
    value k r (Fintype.card U) - point k (Fintype.card U + r) := by
  let c : Cube U := fun _ => none
  let z : U → Bool := fun _ => false
  have full : CubePrice.measure k r c = value k r (Fintype.card U) := by
    simp [CubePrice.measure,c,free,zeros]
  have zero : CubePrice.measure k r (fixed z) = point k (Fintype.card U + r) := by
    simp [CubePrice.measure,z,free,zeros,fixed,value]
  have a : ∑ x, (if x = z then CubePrice.measure k r (fixed x) else 0) = CubePrice.measure k r (fixed z) := by simp
  rw [← full,← zero,← a,integrate,← sum_sub_distrib,integral]
  refine sum_congr rfl fun x _ => ?_
  have h : fits c x := fun _ => .inl rfl
  by_cases g : x = z
  · have no : ¬any x := by simp [any,g,z]
    rw [ite_eq_right no,ite_eq_left h,ite_eq_left g,sub_self]
  have yes : any x := by
    by_contra v
    apply g
    funext j
    cases t : x j
    · rfl
    exact False.elim (v ⟨j,t⟩)
  rw [ite_eq_left yes,ite_eq_left h,ite_eq_right g,sub_zero]

def series (k a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | n+2 => series k a b (n+1) + k * series k a b n

def trace (k : ℤ) (r n : ℕ) : ℤ :=
  value k r n + (-1)^(n+r) * point k (n+r)

theorem shift (k : ℤ) (r n : ℕ) :
    trace k r (n+2) = trace k r (n+1) + k * trace k r n := by
  unfold trace
  rw [step k r (n+1),pair k r n,show n+2+r = (n+r)+2 by omega,
    show n+1+r = (n+r)+1 by omega,point,pow_add,pow_add]
  ring

theorem on_odd {m : ℕ} (size : Fintype.card U = 2*m+1) (k : ℤ) :
    integral k 0 (any (U := U)) = trace k 0 (2*m+1) := by
  rw [any_integral,size,trace]
  simp [pow_succ,pow_mul,sub_eq_add_neg]

theorem on_even {m : ℕ} (size : Fintype.card U = 2*m) (k : ℤ) :
    integral k 1 (any (U := U)) = trace k 1 (2*m) := by
  rw [any_integral,size,trace]
  simp [pow_succ,pow_mul,sub_eq_add_neg]

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
