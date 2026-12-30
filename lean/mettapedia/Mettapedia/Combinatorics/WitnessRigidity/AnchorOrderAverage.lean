import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderTriangle

/-!
# Averaging a constraint over the directed triangles of a complete graph
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

theorem three_terms {r x y z : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : r^3 ≤ x*(y*z)) : 3*r ≤ x+y+z := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (3:ℕ) ≠ 0 by decide)).mp
  have hh : 0 ≤ (x-y)^2*(x+y+7*z) + (y-z)^2*(y+z+7*x) + (z-x)^2*(z+x+7*y) := by
    positivity
  linarith

variable [Fintype H]

def amount (f : H → H → ℝ) (i j k : H) :=
  if i ≠ j ∧ j ≠ k ∧ k ≠ i then f i j else 0

theorem rotate (v : H → H → H → ℝ) :
    (∑ i, ∑ j, ∑ k, v i j k) = ∑ i, ∑ j, ∑ k, v j k i := by
  symm
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem wedge (f : H → H → ℝ) (i j : H) :
    (∑ k, amount f i j k) =
      if i ≠ j then ((Fintype.card H - 2 : ℕ) : ℝ)*f i j else 0 := by
  by_cases h : i = j
  · simp [amount,h]
  have hh : (univ.filter fun k => i ≠ j ∧ j ≠ k ∧ k ≠ i) = (univ.erase i).erase j := by
    ext k
    simp [h,eq_comm,and_comm]
  unfold amount
  rw [← sum_filter,hh,ite_eq_left h,sum_const,card_erase_of_mem (by simp [Ne.symm h]),
    card_erase_of_mem (mem_univ i),card_univ,nsmul_eq_mul,Nat.sub_sub]

theorem triangles (hh : 3 ≤ Fintype.card H) (f : H → H → ℝ)
    (ht : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → 0 ≤ f i j + f j k + f k i) :
    0 ≤ ∑ i, ∑ j ∈ univ.erase i, f i j := by
  have ha (i j k : H) : 0 ≤ amount f i j k + amount f j k i + amount f k i j := by
    by_cases h : i ≠ j ∧ j ≠ k ∧ k ≠ i
    · simpa [amount,h.1,h.2.1,h.2.2] using ht i j k h.1 h.2.1 h.2.2
    have hu : ¬(j ≠ k ∧ k ≠ i ∧ i ≠ j) := by tauto
    have hv : ¬(k ≠ i ∧ i ≠ j ∧ j ≠ k) := by tauto
    simp only [amount,ite_eq_right h,ite_eq_right hu,ite_eq_right hv,zero_add,le_refl]
  have he := sum_nonneg (s := univ) (fun i _ =>
    sum_nonneg (s := univ) fun j _ => sum_nonneg (s := univ) fun k _ => ha i j k)
  simp only [sum_add_distrib] at he
  rw [← rotate (fun i j k => amount f j k i),← rotate (amount f)] at he
  have hu : 0 ≤ ∑ i, ∑ j, ∑ k, amount f i j k := by linarith
  have hp : (0:ℝ) < (↑(Fintype.card H - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card H - 2 by omega)
  apply nonneg_of_mul_nonneg_right _ hp
  rw [mul_sum]
  simp_rw [wedge] at hu
  have hsum (i : H) : (univ.filter fun j => i ≠ j) = univ.erase i := by
    ext j
    simp [ne_comm]
  simpa only [← sum_filter,hsum,mul_sum] using hu

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
