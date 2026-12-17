import Mathlib.Analysis.MeanInequalities

/-!
# A finite covering inequality by conditioning

The proof of Shearer's cardinality inequality uses a single favourable
slice at each step. Relative to the number of cases remaining, the
product of the sizes of the views cannot improve on every slice of a
coordinate determined by those views.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Access.Cover

variable {B Z : Type*}

theorem mean {T : Finset B} (pos : 0 < #T) {a : B → ℝ}
    (nn : ∀ b ∈ T, 0 ≤ a b) {x : ℝ} (small : ∑ b ∈ T, a b ≤ x * #T) :
    ∏ b ∈ T, a b ≤ x^#T := by
  have p : 0 < (#T : ℝ) := by exact_mod_cast pos
  have le := Real.geom_mean_le_arith_mean T (fun _ => 1) a
    (by simp) (by simpa using p) nn
  simp only [Real.rpow_one,sum_const,nsmul_eq_mul,mul_one,one_mul] at le
  have t := le.trans ((div_le_iff₀ p).mpr small)
  have nonneg := prod_nonneg nn
  have u := pow_le_pow_left₀ (Real.rpow_nonneg nonneg _) t (#T)
  rwa [← Real.rpow_mul_natCast nonneg,inv_mul_cancel₀ p.ne',Real.rpow_one] at u

theorem slice {T : Finset B} {U : Finset Z} (pos : 0 < #T) (live : U.Nonempty)
    (a : B → Z → ℕ) (n : Z → ℕ) (w : B → ℕ) (m : ℕ)
    (ok : ∀ b ∈ T, 0 < w b) (sizes : ∀ b ∈ T, ∑ z ∈ U, a b z ≤ w b)
    (mp : 0 < m) (total : ∑ z ∈ U, n z = m) :
    ∃ z ∈ U, (∏ b ∈ T, a b z) * m^#T ≤ (∏ b ∈ T, w b) * (n z)^#T := by
  have mw : 0 < (m : ℝ) := by exact_mod_cast mp
  have ww (b) (hb : b ∈ T) : 0 < (w b : ℝ) := by exact_mod_cast ok b hb
  have budget :
      ∑ z ∈ U, ∑ b ∈ T, (a b z : ℝ) / w b ≤ ∑ z ∈ U, ((n z : ℝ) / m) * #T := by
    rw [sum_comm,← sum_mul,← sum_div,← Nat.cast_sum,total,div_self mw.ne',one_mul]
    calc
      _ ≤ ∑ _b ∈ T, (1:ℝ) := by
        refine sum_le_sum fun b hb => ?_
        rw [← sum_div,← Nat.cast_sum,div_le_iff₀ (ww b hb),one_mul]
        exact_mod_cast sizes b hb
      _ = _ := by simp
  obtain ⟨z,hz,h⟩ : ∃ z ∈ U, ∑ b ∈ T, (a b z : ℝ) / w b ≤ ((n z : ℝ) / m) * #T := by
    by_contra! h
    exact budget.not_gt (sum_lt_sum_of_nonempty live h)
  have le := mean pos (a := fun b => (a b z : ℝ) / w b) (by intros; positivity) h
  rw [prod_div_distrib,div_pow,div_le_div_iff₀ (prod_pos ww) (pow_pos mw _),
    mul_comm ((n z : ℝ)^#T)] at le
  exact ⟨z,hz,by exact_mod_cast le⟩

end Mettapedia.Combinatorics.WitnessRigidity.Access.Cover
