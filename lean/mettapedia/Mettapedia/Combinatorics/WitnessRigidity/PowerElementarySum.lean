import Mettapedia.Combinatorics.WitnessRigidity.PowerElementaryPiece

/-!
# The exact prefix rank as a sum of interval lengths
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
open Finset PrefixRank
open scoped Classical

variable {n m q k r : ℕ}

theorem ticks (N a b : ℕ) :
    (∑ t : Fin N, tick (a ≤ t.val ∧ t.val < b)) = min N b - a := by
  let f (i : ℕ) := tick (a ≤ i ∧ i < b)
  rw [Fin.sum_univ_eq_sum_range f]
  have eq : {i ∈ range N | a ≤ i ∧ i < b} = Ico a (min N b) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  have ef (i : ℕ) : f i = if a ≤ i ∧ i < b then (1:ℕ) else 0 := by
    by_cases h : a ≤ i ∧ i < b <;> simp only [f,tick,h,ite_false]
  simp_rw [ef]
  rw [← sum_filter,eq]
  simp

variable (K : Type*) [Field K]

theorem extra_total (k r : ℕ) :
    (∑ t : Fin (k+r+1), tick (r = 1 ∧ ((k+1 : ℕ) : K) ≠ 0 ∧
        k+r-1 ≤ t.val ∧ t.val < 2)) =
        if r = 1 ∧ ((k+1 : ℕ) : K) ≠ 0 then 2-k else 0 := by
  by_cases e : r = 1 ∧ ((k+1 : ℕ) : K) ≠ 0
  · rw [ite_eq_left e]
    exact Eq.trans (sum_congr rfl fun t _ => tick_iff
      (show (_ ∧ _ ∧ k+r-1 ≤ t.val ∧ t.val < 2) ↔ (k+r-1 ≤ t.val ∧ t.val < 2)
        from ⟨fun h => h.2.2, fun h => ⟨e.1,e.2,h⟩⟩)) ((ticks _ _ _).trans (by have := e.1; omega))
  · rw [ite_eq_right e]
    apply sum_eq_zero
    intro t _
    exact ite_eq_right fun h => e ⟨h.1,h.2.1⟩

noncomputable def intervals (m q k r : ℕ) :=
  (min (k+r+1) (m+r+1) - max (max r 2) (k+r-q)) +
  (min (m+1) (k+r+1-max r 2) - (k-q)) +
  (if r = 1 ∧ ((k+1 : ℕ) : K) ≠ 0 then 2-k else 0)

theorem by_degree (k : ℕ) (hm : 0 < m) (hq : 0 < q) (hr : 0 < r) :
    (actual K m q k r).rank = intervals K m q k r := by
  rw [compression K k hm hq hr]
  simp only [piece_rank K hm hq hr,sum_add_distrib,ticks,extra_total K,intervals]
  omega

end Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
