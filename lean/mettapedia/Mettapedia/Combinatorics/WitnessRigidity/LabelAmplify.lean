import Mettapedia.Combinatorics.WitnessRigidity.LabelHeavy

/-!
# A finite product bound with one exceptional scale
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Ξ Y H L : Type*} [Fintype Ω] [Fintype H]
variable {p : Ω → Y → H} {g : Ξ → Y → L} {s h q t : ℕ}

variable [Fintype Ξ] [DecidableEq H]

omit [Fintype Ω] in
theorem independent_tests (A : Finset H) (P : H → Ξ → Prop) {s b : ℕ}
    (h : ∀ i ∈ A, s * (∑ u, tick (P i u)) ≤ b * Fintype.card Ξ) :
    s^A.card * (∑ v : H → Ξ, tick (∀ i, P i (v i))) ≤
      b^A.card * Fintype.card (H → Ξ) := by
  have he (v : H → Ξ) : tick (∀ i, P i (v i)) ≤ ∏ i, tick (P i (v i)) := by
    by_cases hv : ∀ i, P i (v i)
    · simp [hv]
    · rw [tick_false hv]
      exact Nat.zero_le _
  have hu (i : H) :
      (if i ∈ A then s else 1) * (∑ u, tick (P i u)) ≤
        (if i ∈ A then b else 1) * Fintype.card Ξ := by
    by_cases hi : i ∈ A
    · simpa only [ite_eq_left hi] using h i hi
    simp only [ite_eq_right hi,one_mul,tick_sum]
    exact (card_filter_le _ _).trans card_univ.le
  have hb := prod_le_prod' (s := univ) (fun i _ => hu i)
  rw [prod_mul_distrib,prod_mul_distrib,
    prod_ite_mem_eq A (fun _ => s),prod_ite_mem_eq A (fun _ => b),
    prod_const,prod_const,prod_const,card_univ] at hb
  rw [Fintype.card_fun]
  apply le_trans (Nat.mul_le_mul_left _ (sum_le_sum (fun v _ => he v)))
  rw [← Fintype.prod_sum (fun i u => tick (P i u))]
  exact hb

theorem amplify {s b k r m : ℕ} (hk : 0 < k) (hs : 2*b ≤ s) (hb : 0 < b)
    (h : s^k * r ≤ b^k * m) :
    2^k * (s*r) ≤ 2*b*m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ,pow_succ,mul_assoc,mul_assoc] at h
  have hh := Nat.mul_le_mul_right (s*r) (Nat.pow_le_pow_left hs j)
  rw [mul_pow] at hh
  have hu := hh.trans h
  rw [mul_comm (2^j),mul_assoc] at hu
  have hf := Nat.le_of_mul_le_mul_left hu (Nat.pow_pos hb)
  rw [pow_succ]
  nlinarith only [hf]

omit [Fintype Ω] [Fintype H] [Fintype Ξ] [DecidableEq H] in
theorem absent {w : Ω} {S : Finset Y} {a : L} {v : H → Ξ}
    (h : hits (splitLabel p g) S a (w,v) = 0) :
    ∀ i, hits g (cell p S w i) a (v i) = 0 := by
  intro i
  rw [no_hits] at h ⊢
  intro y hy
  obtain ⟨hy,hi⟩ := mem_filter.mp hy
  simpa only [splitLabel,hi] using h y hy

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
