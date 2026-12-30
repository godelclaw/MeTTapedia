import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthSharp

/-!
# Charging only the distinct terms of a simultaneous certificate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {I W K : Type*} [Fintype I] [Fintype W] [Fintype K]
variable {s : Pins I} {T : W → Pins I} {C : K → Finset W}
variable {α η ε a b c r m k : ℝ}

omit [Fintype W] in
theorem padded_sum (S : Finset W) (w : W → ℕ) (ha : 1 < a) (hm : 0 ≤ m)
    (hk : 0 < k) (hc : (S.card:ℝ) ≤ k) (hs : ∑ i ∈ S, a^(w i) ≤ m) :
    (∑ i ∈ S, (w i:ℝ)) * log a ≤ k * log (1+m/k) := by
  let b := 1+m/k
  have hb : 0 < b := by unfold b;positivity
  have hi : 0 ≤ log b + 1/b - 1 := by
    have hu := log_le_sub_one_of_pos (show 0 < 1/b by positivity)
    rw [log_div one_ne_zero hb.ne',log_one] at hu
    linarith
  have h (i : W) (_ : i ∈ S) :
      (w i:ℝ) * log a ≤ log b + 1/b - 1 + (a^w i - 1)/b := by
    have hu := log_le_sub_one_of_pos (show 0 < a^w i/b by positivity)
    rw [log_div (by positivity) hb.ne',log_pow] at hu
    rw [sub_div]
    linarith
  have ht := sum_le_sum h
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,
    sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at ht
  apply ht.trans
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right hc hi)
    (div_le_div_of_nonneg_right
      ((sub_le_self _ (Nat.cast_nonneg S.card)).trans hs) hb.le))
  change k * _ + m/b ≤ k * log b
  have he : k/b + m/b = k := by
    rw [← add_div,div_eq_iff hb.ne']
    unfold b
    field_simp
  rw [div_eq_mul_inv k b] at he
  rw [one_div]
  linarith only [he]

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
