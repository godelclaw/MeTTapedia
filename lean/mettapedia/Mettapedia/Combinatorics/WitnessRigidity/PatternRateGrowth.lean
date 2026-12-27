import Mettapedia.Combinatorics.WitnessRigidity.SpokeFitLimit
import Mathlib.Analysis.Subadditive

/-!
# A capacity bound from supermultiplicativity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PatternRate
open Finset Priced SpokeFit
open scoped Classical

open Filter Topology
variable {a : ℕ → ℕ} {u k : ℕ}

def Envelope (a : ℕ → ℕ) (b : ℝ) :=
  0 ≤ b ∧ (∀ n : ℕ, 0 < n → (a n : ℝ) ≤ b^n) ∧ Tendsto (root a) atTop (𝓝 b)

theorem growth (pos : ∀ n, 0 < a n) (prod : ∀ i j, a i * a j ≤ a (i+j))
    (ceil : ∀ i, a i ≤ u^i) : ∃ b, Envelope a b := by
  let f (n : ℕ) := -Real.log (a n : ℝ)
  have pa (n) : 0 < (a n : ℝ) := by exact_mod_cast pos n
  have pu : (1 : ℝ) ≤ u := by
    exact_mod_cast (show 1 ≤ u by simpa using Nat.le_trans (pos 1) (ceil 1))
  have sub : Subadditive f := by
    intro i j
    have le : (a i : ℝ) * a j ≤ a (i+j) := by exact_mod_cast prod i j
    have e := Real.log_le_log (mul_pos (pa i) (pa j)) le
    rw [Real.log_mul (pa i).ne' (pa j).ne'] at e
    simpa only [f, neg_add] using neg_le_neg e
  have low : BddBelow (Set.range fun n => f n / n) := by
    refine ⟨-Real.log u, ?_⟩
    rintro _ ⟨n,rfl⟩
    by_cases h : n = 0
    · simpa [h] using neg_nonpos.mpr (Real.log_nonneg pu)
    have le : (a n : ℝ) ≤ (u : ℝ)^n := by exact_mod_cast ceil n
    have e := Real.log_le_log (pa n) le
    rw [Real.log_pow] at e
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mpr
    simpa only [f,neg_mul,mul_comm (Real.log (u : ℝ))] using neg_le_neg e
  refine ⟨Real.exp (-sub.lim), (Real.exp_pos _).le,?_,?_⟩
  · intro n hn
    have e := (le_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp
      (sub.lim_le_div low hn.ne')
    rw [← Real.exp_nat_mul, ← Real.exp_log (pa n),Real.exp_le_exp]
    simpa only [f,neg_neg,mul_neg,mul_comm sub.lim] using neg_le_neg e
  · have e := (Real.continuous_exp.tendsto _).comp (sub.tendsto_lim low).neg
    refine e.congr (fun n => ?_)
    simp only [root,Function.comp_apply,f,neg_mul,neg_neg,div_eq_mul_inv,
      Real.rpow_def_of_pos (pa n)]

/-- A fixed linear loss at every multiplication scale disappears even
when the base is real and the finite bound is only one-sided. -/
theorem remove_loss {b r : ℝ} (hb : 0 ≤ b)
    (h : ∀ d : ℕ, 0 < d → r^d ≤ ((d : ℝ)*k+1) * b^d) : r ≤ b := by
  by_contra! hlt
  have pos := hb.trans_lt hlt
  have nn := div_nonneg hb pos.le
  have lt := (div_lt_one pos).mpr hlt
  have lim : Tendsto (fun d : ℕ => ((d : ℝ)*k+1)*(b/r)^d) atTop (𝓝 0) := by
    have e := ((tendsto_self_mul_const_pow_of_lt_one nn lt).const_mul (k : ℝ)).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one nn lt)
    simpa only [add_mul,one_mul,mul_left_comm (k : ℝ),mul_assoc,mul_zero,add_zero] using e
  obtain ⟨d,e,hd⟩ := ((lim.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_gt_atTop 0)).exists
  rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos pos _)] at e
  exact e.not_ge (h d hd)

end Mettapedia.Combinatorics.WitnessRigidity.PatternRate
