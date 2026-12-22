import Mettapedia.Combinatorics.WitnessRigidity.TensorOrders
import Mettapedia.Combinatorics.WitnessRigidity.OrbitLog

/-!
# The entropy of the output under uniform inputs gives a lower bound
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Tensor
open Finset Real
open scoped Classical
open Jet Mass

variable {n k : ℕ}

theorem logarithms (s : ℕ) (b : Point n → ℕ)
    (u : 3 * (∑ x, b x) ≤ 3^n * s) :
    (3:ℝ)^n * log (rate s) ≤ ∑ x, log (pay (b x)) := by
  have t : log (3:ℝ) ≤ 3 * log (3/2:ℝ) := by
    rw [← show ((3:ℕ) : ℝ) = 3 by norm_num,← log_pow]
    exact log_le_log (by norm_num) (by norm_num)
  have e : (3:ℝ) * (∑ x, (b x : ℝ)) ≤ 3^n * s := by exact_mod_cast u
  have l := mul_le_mul_of_nonneg_right e (show 0 ≤ log (3/2:ℝ) from log_nonneg (by norm_num))
  have g := mul_le_mul_of_nonneg_left t (show 0 ≤ ∑ x, (b x : ℝ) by positivity)
  have i : (2/3:ℝ) = (3/2)⁻¹ := by norm_num
  simp only [rate,pay,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_inv,one_div,
    log_pow,i,log_inv,← sum_mul]
  linarith

theorem entropy {μ : Point n → ℚ} {a : ℚ} (p : ∀ x, 0 < μ x) (q : 0 < a)
    (h : (3:ℝ)^n * (log a - log ((3:ℝ)^n)) ≤ ∑ x, log (μ x)) :
    Returns μ a := by
  intro s b r
  let f (x : Point n) := (μ x : ℝ) * pay (b x)
  have v (x : Point n) : 0 < f x := by
    unfold f
    exact_mod_cast (mul_pos (p x) (pay_pos (b x)))
  have o := sum_pos (s := univ) (fun x _ => v x) univ_nonempty
  have e := Orbit.weighted univ (fun _ => 1) f _ ((3:ℝ)^n) (by simp)
    (fun x _ => v x) o (by positivity) (by simp [Point]) le_rfl
  have l : ∑ x, log (f x) ≤ (3:ℝ)^n * (log (∑ x, f x) - log ((3:ℝ)^n)) := by
    simpa using e
  have eq (x : Point n) : log (f x) = log (μ x) + log (pay (b x)) :=
    log_mul (by exact_mod_cast (p x).ne') (by exact_mod_cast (pay_pos _).ne')
  simp_rw [eq,sum_add_distrib] at l
  have a' : 0 < (a : ℝ) := by exact_mod_cast q
  have b' : 0 < (rate s : ℝ) := by exact_mod_cast rate_pos _
  have g : (a : ℝ) * rate s ≤ ∑ x, f x := by
    apply (log_le_log_iff (mul_pos a' b') o).mp
    rw [log_mul a'.ne' b'.ne']
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3^n by positivity)
    linarith [logarithms s b r]
  unfold f at g
  exact_mod_cast g

theorem uniform_entropy {Y : Type*} (f : Point n → Y) {a : ℚ} (p : 0 < a)
    (h : ∑ x, log (#(cell f (f x))) ≤ (3:ℝ)^n * (log ((3:ℝ)^n) - log a)) :
    Supports f a := by
  refine by_size (entropy (share_pos f) p ?_)
  simp only [share,one_div,Rat.cast_inv,Rat.cast_natCast,log_inv,sum_neg_distrib]
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.Tensor
