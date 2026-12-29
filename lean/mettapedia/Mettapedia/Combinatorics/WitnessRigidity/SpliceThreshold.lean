import Mettapedia.Combinatorics.WitnessRigidity.ServiceProfile
import Mettapedia.Combinatorics.WitnessRigidity.SpliceMajorization

/-!
# Testing doubly stochastic transfers by a prescribed service capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset
open scoped Classical BigOperators

noncomputable section


open Service
variable {T : Type*} [Fintype T] {u v : T → ℚ} {D : T → T → ℚ}

def charge (D : T → T → ℚ) (u : T → ℚ) (k : ℚ) (x : T) :=
  ∑ y, D x y * max (u y - k) 0

theorem Transport.total_charge (h : Transport D u v) (k : ℚ) :
    ∑ x, charge D u k x = excess u k := by
  unfold charge
  rw [sum_comm]
  simp [← sum_mul,h.column,excess]

theorem Transport.row_gap (h : Transport D u v) (k : ℚ) (x : T) :
    v x - k = ∑ y, D x y * (u y - k) := by
  simp_rw [mul_sub,sum_sub_distrib,h.apply,← sum_mul,h.row,one_mul]

theorem Transport.le_charge (h : Transport D u v) (k : ℚ) (x : T) :
    max (v x - k) 0 ≤ charge D u k x := by
  apply max_le
  · rw [h.row_gap]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (h.nonneg x y)
  exact sum_nonneg fun y _ => mul_nonneg (h.nonneg x y) (le_max_right _ _)

theorem Majorizes.excess_le (h : Majorizes u v) (k : ℚ) : excess v k ≤ excess u k := by
  obtain ⟨D,h⟩ := h
  rw [← h.total_charge]
  exact sum_le_sum fun x _ => h.le_charge k x

/-- A source value strictly to either side stays strictly on that
side whenever the corresponding transport coefficient is positive. -/
def PreservesSide (D : T → T → ℚ) (u v : T → ℚ) (k : ℚ) :=
  ∀ x y, 0 < D x y → (k < u y → k < v x) ∧ (u y < k → v x < k)

theorem Transport.equal_iff (h : Transport D u v) (k : ℚ) :
    excess v k = excess u k ↔ PreservesSide D u v k := by
  rw [← h.total_charge]
  unfold excess
  rw [sum_eq_sum_iff_of_le (fun x _ => h.le_charge k x)]
  constructor
  · intro ht x y hy
    specialize ht x (mem_univ _)
    constructor
    · intro hu
      by_contra! hh
      rw [max_eq_right (sub_nonpos.mpr hh)] at ht
      have hp := mul_pos hy ((sub_pos.mpr hu).trans_le (le_max_left (u y-k) 0))
      apply (show 0 < charge D u k x → False from fun h => h.ne ht)
      exact (hp.trans_le (single_le_sum
        (f := fun t => D x t * max (u t-k) 0)
        (fun _ _ => mul_nonneg (h.nonneg _ _) (le_max_right _ _)) (mem_univ y)))
    intro hu
    by_contra! hh
    rw [max_eq_left (sub_nonneg.mpr hh),h.row_gap] at ht
    have hc := (sum_eq_sum_iff_of_le (s := univ) (fun t _ =>
      mul_le_mul_of_nonneg_left (le_max_left (u t-k) 0) (h.nonneg x t))).mp ht y (mem_univ _)
    exact (mul_lt_mul_of_pos_left ((sub_neg.mpr hu).trans_le (le_max_right (u y-k) 0)) hy).ne hc
  intro ht x _
  rcases le_total (v x) k with hx|hx
  · rw [max_eq_right (sub_nonpos.mpr hx)]
    symm
    apply sum_eq_zero
    intro y _
    rcases (h.nonneg x y).eq_or_lt with he|hy
    · simp [← he]
    have hu := le_of_not_gt (fun h => hx.not_gt ((ht x y hy).1 h))
    rw [max_eq_right (sub_nonpos.mpr hu),mul_zero]
  rw [max_eq_left (sub_nonneg.mpr hx),h.row_gap]
  apply sum_congr rfl
  intro y _
  rcases (h.nonneg x y).eq_or_lt with he|hy
  · simp [← he]
  have hu := le_of_not_gt (fun h => hx.not_gt ((ht x y hy).2 h))
  rw [max_eq_left (sub_nonneg.mpr hu)]

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
