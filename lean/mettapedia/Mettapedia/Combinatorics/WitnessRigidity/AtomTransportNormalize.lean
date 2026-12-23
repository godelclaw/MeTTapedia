import Mettapedia.Combinatorics.WitnessRigidity.AtomTransportDistance

/-!
# From a signed approximation to two probability laws
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw LayerTransport
open scoped Classical


theorem split_absolute {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u = 0 ∨ v = 0) : |x - u| + |y - v| ≤ |x - u - (y - v)| + 2 * min x y := by
  have hh := le_abs_self (x-u-(y-v))
  have hl := neg_le_abs (x-u-(y-v))
  rcases h with rfl|rfl <;> simp only [sub_zero] at hh hl
  · rw [sub_zero,abs_of_nonneg hx]
    rcases le_total x y with h|h
    · rw [min_eq_left h]; rcases le_total 0 (y-v) with he|he
      · rw [abs_of_nonneg he]; linarith
      rw [abs_of_nonpos he]; linarith
    rw [min_eq_right h]; rcases le_total 0 (y-v) with he|he
    · rw [abs_of_nonneg he]; linarith
    rw [abs_of_nonpos he]; linarith
  rw [sub_zero,abs_of_nonneg hy]
  rcases le_total x y with h|h
  · rw [min_eq_left h]; rcases le_total 0 (x-u) with he|he
    · rw [abs_of_nonneg he]; linarith
    rw [abs_of_nonpos he]; linarith
  rw [min_eq_right h]; rcases le_total 0 (x-u) with he|he
  · rw [abs_of_nonneg he]; linarith
  rw [abs_of_nonpos he]; linarith

variable {X : Type*} [Fintype X]

def distance (p q : X → ℝ) := ∑ x, |p x - q x|

variable {p q u v : X → ℝ} {a : ℝ}

theorem split (hp : Law p) (hq : Law q) (hu : Law u) (hv : Law v) (hd : Apart u v)
    (ha : 0 ≤ a) : distance p (a • u) + distance q (a • v) ≤
      distance (p - a • u) (q - a • v) + (2 - distance p q) := by
  unfold distance
  rw [overlap hp hq,sub_sub_cancel,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  apply split_absolute (hp.nn x) (hq.nn x) (mul_nonneg ha (hu.nn x)) (mul_nonneg ha (hv.nn x))
  rcases (hu.nn x).eq_or_lt with he|he
  · exact Or.inl (by rw [← he,mul_zero])
  have hz := le_antisymm (le_of_not_gt (hd x he)) (hv.nn x)
  exact Or.inr (by rw [hz,mul_zero])

theorem normalize (hp : Law p) (hu : Law u) (a : ℝ) :
    distance p u ≤ 2 * distance p (a • u) := by
  have hh := abs_sum_le_sum_abs (fun x => p x - a * u x) univ
  rw [sum_sub_distrib,← mul_sum,hp.total,hu.total,mul_one,abs_sub_comm] at hh
  have he (x) : |p x - u x| ≤ |p x - a * u x| + |a - 1| * u x := by
    have hc : |a - 1| * u x = |a*u x-u x| := by
      conv => lhs; rhs; rw [← abs_of_nonneg (hu.nn x)]
      rw [← abs_mul,sub_mul,one_mul]
    rw [hc]
    exact abs_sub_le _ _ _
  have ht := sum_le_sum (s := univ) (fun x _ => he x)
  rw [sum_add_distrib,← mul_sum,hu.total,mul_one] at ht
  simp only [distance,Pi.smul_apply,smul_eq_mul]
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
