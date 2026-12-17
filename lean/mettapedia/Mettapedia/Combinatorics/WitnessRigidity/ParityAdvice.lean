import Mettapedia.Combinatorics.WitnessRigidity.ParityProjection

/-!
# Shared advice and multiplicity

Allow the reader matrix and the offset to depend arbitrarily on
the entire label. Measure the uniform mass of inputs covered by
each label, counting multiple compatible labels separately.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {B L H : Type*}
  [Fintype B] [Fintype L] [Fintype H] [DecidableEq B] [DecidableEq L]

theorem weighted (many : 8 ≤ Fintype.card L)
    (A : H → B → L → B → F) (z : H → B → F)
    (μ : H → ℝ) (nn : ∀ h, 0 ≤ μ h) :
    (𝔼 x, ∑ h, μ h * hit ((fun b => signedParity (x b)) = reader (A h) (z h) x)) ≤
      (∑ h, μ h) * (1/2 : ℝ)^Fintype.card B := by
  rw [expect_sum_comm,sum_mul]
  refine sum_le_sum fun h _ => ?_
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (direct_product _ _ many) (nn _)

theorem success (many : 8 ≤ Fintype.card L) (A : H → B → L → B → F) (z : H → B → F)
    (advice : (B → L → Bool) → H) :
    (𝔼 x, hit ((fun b => signedParity (x b)) = reader (A (advice x)) (z (advice x)) x)) ≤
      (Fintype.card H : ℝ) / 2^Fintype.card B := by
  have bound := weighted many A z (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one,one_div,
    inv_pow,← div_eq_mul_inv] at bound
  refine le_trans (expect_le_expect fun x _ => ?_) bound
  exact single_le_sum (f := fun h =>
    hit ((fun b => signedParity (x b)) = reader (A h) (z h) x))
    (fun _ _ => hit_nonneg _) (mem_univ (advice x))

theorem labels (many : 8 ≤ Fintype.card L) (A : H → B → L → B → F) (z : H → B → F)
    (ok : ∀ x, ∃ h, (fun b => signedParity (x b)) = reader (A h) (z h) x) :
    2^Fintype.card B ≤ Fintype.card H := by
  choose h correct using ok
  have bound := success many A z h
  simp_rw [fun x => hit_true (correct x),Fintype.expect_const] at bound
  have le := (one_le_div (by positivity : 0 < (2 : ℝ)^Fintype.card B)).mp bound
  exact_mod_cast le

theorem bits_needed {S : Type*} [Fintype S] [DecidableEq S] (many : 8 ≤ Fintype.card L)
    (A : (S → Bool) → B → L → B → F) (z : (S → Bool) → B → F)
    (ok : ∀ x, ∃ h, (fun b => signedParity (x b)) = reader (A h) (z h) x) :
    Fintype.card B ≤ Fintype.card S := by
  have le := labels many A z ok
  rw [Fintype.card_fun,Fintype.card_bool] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

omit [DecidableEq B] [DecidableEq L] in
theorem advice_sharp (x : B → L → Bool) :
    ∃ h : B → Bool, (fun b => signedParity (x b)) =
      reader (fun _ _ => 0) (fun b => spin F (h b)) x := by
  exact ⟨fun b => productBit (x b),by simp [reader,spin_product,signedParity]⟩

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
