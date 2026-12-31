import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Weighted incidences of shortest paths in a four-cube

Index the vertices by the low four bits. The optional omitted vertex
is zero. Distances are Hamming distances. A shortest path is an order
of the differing bits, with orders passing through the omitted vertex
removed. The two facets tested here are perpendicular to the last bit.
-/

set_option autoImplicit false
open Finset

namespace Mettapedia.Combinatorics.CubePathIncidence

def dist (v w : ℕ) :=
  let z := v ^^^ w
  z % 2 + z/2 % 2 + z/4 % 2 + z/8 % 2

def count (hole : Bool) (v w : ℕ) :=
  (dist v w).factorial -
    if hole && dist v w == dist v 0 + dist 0 w then
      (dist v 0).factorial * (dist 0 w).factorial
    else 0

def valid (hole : Bool) (v : ℕ) := !hole || v != 0

/-- Edge incidences over all admissible orders of the changed bits. -/
def visits (hole : Bool) (i v w : ℕ) : ℕ :=
  if valid hole i && valid hole v && valid hole w && dist v w == dist v i + dist i w then
    2 * count hole v i * count hole i w -
      (if v == i then count hole v w else 0) - (if w == i then count hole v w else 0)
  else 0

def incidence (hole : Bool) (i v w : ℕ) : ℕ :=
  visits hole i v w * (360 / count hole v w)

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def column (hole side : Bool) (i : ℕ) :=
  total (fun v => if decide (8 ≤ v) == side then total (incidence hole i v) 16 else 0) 16


set_option maxHeartbeats 1600000 in
theorem divisible : ∀ (hole : Bool) (v w : Fin 16),
    valid hole v → valid hole w → 0 < count hole v w ∧ 360 % count hole v w = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem max_column : ∀ (hole side : Bool) (i : Fin 16),
    column hole side i ≤ if hole then 15888 else 15840 := by
  decide +kernel

theorem attained : column true false 7 = 15888 ∧ column false false 0 = 15840 := by
  decide +kernel

private lemma total_eq_sum (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, sum_range_succ]

noncomputable section

def average (hole : Bool) (i v w : ℕ) : ℝ :=
  (visits hole i v w : ℝ) / count hole v w

lemma average_eq (hole : Bool) (i v w : ℕ) (hv : v < 16) (hw : w < 16) :
    average hole i v w = (incidence hole i v w : ℝ) / 360 := by
  unfold average incidence
  by_cases h : valid hole v ∧ valid hole w
  · obtain ⟨hc,hm⟩ := divisible hole ⟨v,hv⟩ ⟨w,hw⟩ h.1 h.2
    have hh : (360 / count hole v w) * count hole v w = 360 :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
    have hh' : ((360 / count hole v w : ℕ) : ℝ) * count hole v w = 360 := by exact_mod_cast hh
    have hc' : (0 : ℝ) < count hole v w := by exact_mod_cast hc
    rw [Nat.cast_mul, div_eq_div_iff hc'.ne' (by norm_num), mul_assoc, hh']
  · have hz : visits hole i v w = 0 := by
      unfold visits
      split
      · simp at *; grind
      · rfl
    simp [hz]

def facet (side : Bool) := (range 16).filter (fun v => decide (8 ≤ v) = side)

def coefficient (hole side : Bool) (i : ℕ) :=
  (∑ v ∈ facet side, ∑ w ∈ range 16, average hole i v w) / (if hole then (15:ℝ) else 16)

lemma coefficient_eq (hole side : Bool) (i : ℕ) :
    coefficient hole side i =
        ((column hole side i : ℝ) / 360) / (if hole then (15:ℝ) else 16) := by
  unfold coefficient column facet
  congr 1
  simp_rw [total_eq_sum, beq_iff_eq, ← sum_filter]
  rw [Nat.cast_sum]
  simp_rw [Nat.cast_sum]
  rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [sum_mul]
  simp_rw [← div_eq_mul_inv]
  exact sum_congr rfl fun w hw => average_eq hole i v w
    (mem_range.mp (mem_filter.mp hv).1) (mem_range.mp hw)


lemma coefficient_le (hole side : Bool) (i : ℕ) (hi : i < 16) :
    coefficient hole side i ≤ 662/225 := by
  have hc : (column hole side i : ℝ) ≤ (if hole then (15888:ℝ) else 15840) := by
    have := max_column hole side ⟨i,hi⟩
    split <;> split at this <;> first | contradiction | exact_mod_cast this
  rw [coefficient_eq]
  cases hole <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hc ⊢ <;> linarith

theorem facet_weight (hole side : Bool) (b : ℕ → ℝ)
    (hb : ∀ i ∈ range 16, 0 ≤ b i) :
    ∑ i ∈ range 16, coefficient hole side i * b i ≤
      (662/225) * ∑ i ∈ range 16, b i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (coefficient_le hole side i (mem_range.mp hi)) (hb i hi)

/-- The extra direct crossing uses each retained endpoint at most once.
The division by four is the size of the trimmed sample. -/
theorem trimmed_weight (hole side : Bool) (b : ℕ → ℝ)
    (hb : ∀ i ∈ range 16, 0 ≤ b i) :
    ((∑ i ∈ range 16, coefficient hole side i * b i) + (∑ i ∈ facet side, b i)) / 4 ≤
      (887/900) * ∑ i ∈ range 16, b i := by
  have h : facet side ⊆ range 16 := filter_subset _ _
  have hx := sum_le_sum_of_subset_of_nonneg (f := b) h (fun i hi _ => hb i hi)
  linarith [facet_weight hole side b hb]

end

end Mettapedia.Combinatorics.CubePathIncidence
