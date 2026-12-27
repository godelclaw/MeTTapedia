import Mettapedia.Combinatorics.WitnessRigidity.FrameCountIndependence

/-!
# Sharp support bound on frames over a finite field
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FrameCount
open Finset Submodule Module
open scoped Classical

noncomputable section

variable {n k : ℕ} {q : ℚ}

/-- The maximum number of ordered independent vectors passing all tests,
with field size q, ambient dimension n and k vectors. -/
def peak (q : ℚ) (n : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => (q-1) * ((q^n - q^k) * peak q n k + q^k * peak q (n-1) k) / q

theorem peak_pos (a : 1 < q) (b : k ≤ n) : 0 < peak q n k := by
  induction k generalizing n with
  | zero => simp [peak]
  | succ k ih =>
    rw [peak]
    have x := sub_pos.mpr (pow_lt_pow_right₀ a (show k < n by omega))
    have y := ih (n := n) (by omega)
    have z := ih (n := n-1) (by omega)
    have p : 0 < q := by linarith
    have r : 0 < q-1 := by linarith
    positivity

theorem peak_step (a : 1 < q) (b : k < n) {x y z : ℚ}
    (h : q * z = (q-1) * ((q^n - q^k) * x + q^k * y))
    (u : x ≤ peak q n k) (v : y ≤ peak q (n-1) k) :
    z ≤ peak q n (k+1) ∧ (z = peak q n (k+1) ↔ x = peak q n k ∧ y = peak q (n-1) k) := by
  have p : 0 < q := by linarith
  have r : 0 < q-1 := by linarith
  have d := sub_pos.mpr (pow_lt_pow_right₀ a b)
  have f := pow_pos p k
  rw [peak,le_div_iff₀ p,eq_div_iff p.ne',mul_comm z,h]
  rw [mul_le_mul_iff_right₀ r,mul_right_inj' r.ne']
  have i := mul_le_mul_of_nonneg_left u d.le
  have j := mul_le_mul_of_nonneg_left v f.le
  refine ⟨add_le_add i j,?_⟩
  constructor
  · intro e
    exact ⟨mul_left_cancel₀ d.ne' (by linarith),mul_left_cancel₀ f.ne' (by linarith)⟩
  rintro ⟨rfl,rfl⟩
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.FrameCount
