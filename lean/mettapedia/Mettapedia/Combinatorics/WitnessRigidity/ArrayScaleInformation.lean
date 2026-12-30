import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleCrossover

/-!
# The entropy lower bound from a single binomial layer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


theorem binomial_layer (hx : 0 < x) (hk : k ≤ m) :
    (m.choose k:ℝ) ≤ exp (k*log x+m/x) := by
  let f := fun j => (1/x)^j * (m.choose j:ℝ)
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hx]
  calc
    _ = x^k * f k := by unfold f; rw [div_pow,one_pow]; field_simp
    _ ≤ x^k * ∑ j ∈ range (m+1), f j := by
      exact mul_le_mul_of_nonneg_left (single_le_sum (f := f)
        (fun _ _ => by unfold f; positivity) (mem_range.mpr (Nat.lt_succ_iff.mpr hk))) (by positivity)
    _ = x^k * (1/x+1)^m := by rw [add_pow]; simp [f]
    _ ≤ _ := by
      rw [show (m:ℝ)/x = m*(1/x) by ring,Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _) (by positivity)

theorem information (hn : 0 < n) (hu : 0 < u) (hx : 1 < ratio n u)
    (hc : TwoFamilies.Circle.Admissible m n (m*u)) :
    intensity n u ≤ density n m u * (1 + 1/log (ratio n u)) := by
  let q := ratio n u
  have hp : 0 < q := by unfold q; linarith
  have hl : 0 < log q := Real.log_pos hx
  obtain ⟨k,hk,hk',hh⟩ := hc
  have h₁ : log n ≤ k*log q + m/q := by
    rw [Real.log_le_iff_le_exp (by positivity : 0 < (n:ℝ))]
    exact (Nat.cast_le.mpr hh).trans (binomial_layer hp (by omega))
  have h₂ : (k:ℝ) ≤ m/q := by
    apply (le_div_iff₀ hp).mpr
    unfold q ratio
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (u:ℝ)),mul_comm (k:ℝ)]
    exact_mod_cast hk'
  change log n/(q*log q) ≤ (m:ℝ)/q^2*(1+1/log q)
  calc
    _ ≤ ((m:ℝ)/q*log q + m/q)/(q*log q) :=
      div_le_div_of_nonneg_right (h₁.trans
        (add_le_add_left (mul_le_mul_of_nonneg_right h₂ hl.le) _)) (by positivity)
    _ = _ := by field_simp

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
