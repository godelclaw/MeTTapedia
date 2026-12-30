import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingScore

/-!
# An exponential envelope for star moments
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead Real ReadProduct FiniteCoupling SkipLaw SkipTrace SkipLoad
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I C : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n k : ℕ} {S T : Finset I} {i j : I} {paint : I × I → C}
variable {x : Bits I}

theorem endpoints {f : ℕ → ℝ} (hp : ∀ i, 0 < f i)
    (hc : ∀ i, f (i+1)^2 ≤ f i * f (i+2)) {m : ℕ} {u : ℝ}
    (h₀ : f 0 ≤ u) (hm : f m ≤ u) {i : ℕ} (hi : i ≤ m) : f i ≤ u := by
  have up (j : ℕ) (hj : u < f j) : f j < f (j+1) := by
    induction j with
    | zero => exact (hj.not_ge h₀).elim
    | succ j ih =>
      have he : f j < f (j+1) := by
        rcases le_or_gt (f j) u with h|h
        · exact h.trans_lt hj
        exact ih h
      apply lt_of_mul_lt_mul_left _ (hp (j+1)).le
      rw [← sq]
      exact (hc j).trans_lt (mul_lt_mul_of_pos_right he (hp (j+2)))
  by_contra! h
  apply hm.not_gt
  clear hm
  induction hi with
  | refl => exact h
  | step h' ih => exact ih.trans (up _ ih)

def price (n : ℕ) := (1+(7/8:ℝ)^n)^25 * 2^n

theorem step (n : ℕ) : price (n+1)^2 ≤ price n * price (n+2) := by
  have he : (1+(7/8:ℝ)^(n+1))^2 ≤ (1+(7/8:ℝ)^n)*(1+(7/8:ℝ)^(n+2)) := by
    rw [pow_add,pow_add]
    nlinarith [show 0 ≤ (7/8:ℝ)^n by positivity]
  unfold price
  rw [mul_pow,← pow_mul,pow_mul' (1+(7/8:ℝ)^(n+1)),mul_mul_mul_comm,← mul_pow,← pow_add,
    ← pow_mul (2:ℝ) (n+1),show (n+1)*2=n+(n+2) by omega]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) he _) (by positivity)

theorem envelope (n : ℕ) :
    (1+(7/8:ℝ)^n)^100 ≤ 64+2^100*(1/16)^n := by
  by_cases hn : n ≤ 23
  · have hh : price n ≤ 2^25 :=
      endpoints (f := price) (by intro i;unfold price;positivity) step
        (by norm_num [price]) (by norm_num [price]) hn
    have he := pow_le_pow_left₀ (show 0 ≤ price n by unfold price;positivity) hh 4
    rw [price,mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm n, pow_mul (2:ℝ) 4 n] at he
    apply le_add_of_nonneg_of_le (by norm_num)
    rw [one_div, inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    norm_num at he ⊢
    exact he
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  have he := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num)
    (show 24 ≤ n by omega)
  exact (pow_le_pow_left₀ (by positivity) (add_le_add_right he (1:ℝ)) 100).trans (by norm_num)

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
