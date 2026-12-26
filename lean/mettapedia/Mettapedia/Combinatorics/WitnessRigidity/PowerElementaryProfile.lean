import Mettapedia.Combinatorics.WitnessRigidity.PowerElementarySum

/-!
# A closed profile for every proper cut

The smaller side contributes a linear cap on rank. Both the cap
and the overall width bound are simultaneously sharp at balance.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
open Finset PrefixRank
open scoped Classical

variable {n m q k r : ℕ}

variable (K : Type*) [Field K]

noncomputable def peak (n k r : ℕ) : ℕ :=
  if r = 1 ∧ k = 1 then 2 + tick ((2 : K) ≠ 0)
  else if r = 1 ∧ 2 ≤ k then min (2*k) (min n (2*(n-k+1)))
  else 2*(min k (n-k)+1)

def cap (m q k r : ℕ) : ℕ :=
  2*min m q + if r = 1 ∧ 2 ≤ k then 1 else 2

theorem larger (hm : 0 < m) (hq : 0 < q) (hk : k ≤ m+q) (hr : 2 ≤ r) :
    intervals K m q k r = 2*(min (min k (m+q-k)) (min m q)+1) := by
  rw [intervals,ite_eq_right (by omega : ¬(r = 1 ∧ ((k+1 : ℕ) : K) ≠ 0))]
  omega

theorem linear (hm : 0 < m) (hq : 0 < q) (hk : k ≤ m+q) (h : 2 ≤ k) :
    intervals K m q k 1 =
      min (min (2*k) (min (m+q) (2*(m+q-k+1)))) (2*min m q+1) := by
  have z : 2-k = 0 := by omega
  rw [intervals,z,ite_self,add_zero]
  omega

theorem small (hm : 0 < m) (hq : 0 < q) :
    intervals K m q 1 1 = 2 + tick ((2 : K) ≠ 0) := by
  have a : min (1+1+1) (m+1+1) - max (max 1 2) (1+1-q) = 1 := by omega
  have b : min (m+1) (1+1+1-max 1 2) - (1-q) = 1 := by omega
  rw [intervals,a,b]
  norm_num [tick]

theorem constant (m q : ℕ) : intervals K m q 0 1 = 2 := by
  simp [intervals]

theorem profile (hm : 0 < m) (hq : 0 < q) (hk : k ≤ m+q) (hr : 0 < r) :
    (actual K m q k r).rank = min (peak K (m+q) k r) (cap m q k r) := by
  rw [by_degree K k hm hq hr]
  by_cases e : r = 1
  · subst r
    rcases k with _|_|k
    · simp [constant K m q,peak,cap]
    · rw [small K hm hq]
      norm_num [peak,cap]
      unfold tick
      split <;> omega
    · rw [linear K hm hq hk (by omega)]
      simp [peak,cap]
  · rw [larger K hm hq hk (by omega)]
    simp only [peak,cap,e,false_and,ite_false]
    omega

end Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
