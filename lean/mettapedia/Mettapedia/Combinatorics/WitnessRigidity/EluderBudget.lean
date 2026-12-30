import Mettapedia.Combinatorics.WitnessRigidity.EluderMaximal

/-!
# A combined budget for routing and terminal observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Eluder
open Finset Priced
open scoped Classical

noncomputable section

variable {Q : Type*} {P : (Q → Bool) → Prop} {x y : Q → Bool}
variable {S T : Finset Q} {q : Q} {m n d : ℕ}

variable {H : (Q → Bool) → Prop} {V : Finset Q} {z : Q → Bool}

variable {O : Type*} [DecidableEq Q] {t : QueryTree Q Bool O d}
variable {E : Finset (Q → Bool)}


omit [DecidableEq Q] in
theorem private_le (ht : T ⊆ S)
    (hp : ∀ i ∈ T, ∃ z, H z ∧ z i ≠ false ∧ ∀ j ∈ T, j ≠ i → z j = false) :
    T.card ≤ rank H S := by
  let f := different H (fun _ => false)
  suffices hh : Private f (fixed (fun _ => (0 : ℕ))) T by
    exact (sequence_iff.mpr ⟨_,card_le_width ht hh⟩).le
  intro i hi
  obtain ⟨z,hz,he,h⟩ := hp i hi
  refine ⟨z,⟨hz,he⟩,?_⟩
  intro j hj hj' _
  by_contra hn
  exact hj'.2 (h _ hj hn)

omit [DecidableEq Q] in
theorem fit (h : m + d ≤ n) :
    (2:ℚ)^m ≤ weight d * 2^n := by
  rw [weight,one_div,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

/-- A terminal record costs a variable number of bits on each path.
The individual costs need no common bound separate from the routing costs. -/
theorem Incomparable.budget (h : Incomparable H t E)
    (hp : ∀ u ∈ E, ∀ v ∈ E, H (mask u v)) (c : (Q → Bool) → ℕ)
    (hc : ∀ x ∈ E, c x + (rank H (t.trace x) - 1) ≤ n) :
    ∑ x ∈ E, 2^(c x) ≤ 2^n := by
  have he : (∑ x ∈ E, (2:ℚ)^(c x)) ≤ 2^n := by
    refine le_trans (sum_le_sum fun x hx => fit (hc x hx)) ?_
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (h.kraft hp) (by positivity : 0 ≤ (2:ℚ)^n)).trans_eq
      (one_mul _)
  exact_mod_cast he

theorem pool (H : (Q → Bool) → Prop) (t : QueryTree Q Bool O d)
    (hp : ∀ u ∈ E, ∀ v ∈ E, H (mask u v)) (c : (Q → Bool) → ℕ)
    (hc : ∀ x ∈ E, c x + (rank H (t.trace x) - 1) ≤ n) :
    ∃ B ⊆ E, (∀ x ∈ E, ∃ y ∈ B, Below H (t.trace x) (t.trace y)) ∧
      ∑ y ∈ B, 2^(c y) ≤ 2^n := by
  obtain ⟨B,hb,hi,hu⟩ := maximal H t E
  exact ⟨B,hb,hu,hi.budget (fun x hx y hy => hp x (hb hx) y (hb hy)) c
    (fun x hx => hc x (hb hx))⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Eluder
