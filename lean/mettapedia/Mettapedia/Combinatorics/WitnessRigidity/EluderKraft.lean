import Mettapedia.Combinatorics.WitnessRigidity.EluderSplits

/-!
# Kraft inequality for the genuine splits of an arbitrary adaptive tree
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Eluder
open Finset Priced
open scoped Classical

noncomputable section

variable {Q : Type*} {P : (Q → Bool) → Prop} {x y : Q → Bool}
variable {S T : Finset Q} {q : Q} {m n d : ℕ}

variable {O : Type*} [DecidableEq Q] {t : QueryTree Q Bool O d}
variable {E : Finset (Q → Bool)}


def weight (n : ℕ) := (1/2 : ℚ)^n

@[simp] theorem weight_zero : weight 0 = 1 := by simp [weight]

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight;positivity

theorem weight_add (m n : ℕ) : weight (m+n) = weight m * weight n := pow_add _ _ _

theorem weight_succ (n : ℕ) : weight (n+1) = weight n / 2 := by
  rw [weight_add]
  simp [weight,div_eq_mul_inv]

theorem weight_anti : StrictAnti weight := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [weight_succ]
  have hp := weight_pos n
  linarith

theorem weight_le : weight m ≤ weight n ↔ n ≤ m := by
  exact ⟨fun h => le_of_not_gt fun h' => (weight_anti h').not_ge h,fun h => weight_anti.antitone h⟩

omit [DecidableEq Q] in
theorem split_sum (E : Finset (Q → Bool)) (f : (Q → Bool) → ℚ) (q : Q) :
    ∑ y ∈ E, f y = ∑ y ∈ split E q false, f y + ∑ y ∈ split E q true, f y := by
  simpa [split] using (sum_filter_add_sum_filter_not E (fun y => y q = false) f).symm

theorem Apart.kraft (h : Apart t E) :
    ∑ x ∈ E, weight (forks t E x) ≤ 1 := by
  induction t generalizing E with
  | done =>
    have hh : E.card ≤ 1 := card_le_one.mpr (fun x hx y hy => h x hx y hy (by simp [QueryTree.trace]))
    simpa [forks] using (show (E.card : ℚ) ≤ 1 by exact_mod_cast hh)
  | ask i t ih =>
    let k := if branches E i then 1 else 0
    have he (b) : (∑ x ∈ split E i b, weight (forks (.ask i t) E x)) ≤ weight k := by
      calc
        _ = (∑ x ∈ split E i b, weight (forks (t b) (split E i b) x)) * weight k := by
          rw [sum_mul]
          exact sum_congr rfl fun x hx => by rw [forks,(split_mem.mp hx).2,weight_add]
        _ ≤ _ := (mul_le_mul_of_nonneg_right (ih b (h.child b)) (weight_pos _).le).trans_eq
          (one_mul _)
    rw [split_sum _ _ i]
    by_cases hc : branches E i
    · exact (add_le_add (he false) (he true)).trans_eq (by norm_num [k,hc,weight])
    · have hk : weight k = 1 := by simp [k,hc]
      unfold branches at hc
      by_cases hl : (split E i false).Nonempty
      · rw [not_nonempty_iff_eq_empty.mp (mt (And.intro hl) hc),sum_empty,add_zero]
        exact (he _).trans_eq hk
      rw [not_nonempty_iff_eq_empty.mp hl,sum_empty,zero_add]
      exact (he _).trans_eq hk

theorem Apart.priced (h : Apart t E) (p : (Q → Bool) → ℕ)
    (hp : ∀ x ∈ E, forks t E x ≤ p x) :
    ∑ x ∈ E, weight (p x) ≤ 1 :=
  le_trans (sum_le_sum fun x hx => weight_le.mpr (hp x hx)) h.kraft

end

end Mettapedia.Combinatorics.WitnessRigidity.Eluder
