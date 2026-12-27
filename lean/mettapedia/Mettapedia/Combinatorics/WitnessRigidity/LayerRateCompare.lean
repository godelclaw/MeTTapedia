import Mettapedia.Combinatorics.WitnessRigidity.LayerRatePascal

/-!
# Compare rates by integer inequalities
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LayerRate
open Finset Matrix SubsetTest ResidualKernel SquarePair CoreMinor IdealLoss
open scoped Classical

variable {K Y D : Type*} [Field K] [Fintype Y] [DecidableEq Y]
  [Fintype D] [DecidableEq D] {t d n r b : ℕ} {a : ℕ → ℕ}

abbrev Bound (n r b : ℕ) := r^24 * 70^n ≤ b^24 * 6714^n

theorem Bound.mono {s : ℕ} (u : Bound n r b) (le : s ≤ r) : Bound n s b :=
  le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le 24)) u

theorem Bound.add {m s c : ℕ} (u : Bound n r b) (v : Bound m s c) :
    Bound (n+m) (r*s) (b*c) := by
  rw [Bound,mul_pow,pow_add,mul_pow,pow_add,mul_mul_mul_comm,mul_mul_mul_comm (b^24)]
  exact Nat.mul_le_mul u v

theorem next_bound {s : ℕ} (u : Bound n r b) (slow : 1000*s ≤ 1209*r) : Bound (n+1) s b := by
  have v : Bound 1 1209 1000 := by decide +kernel
  have w := (u.add v).mono (show s * 1000 ≤ r * 1209 by rwa [mul_comm,mul_comm r])
  rw [Bound,mul_pow,mul_pow,mul_right_comm (s^24),mul_right_comm (b^24)] at w
  exact Nat.le_of_mul_le_mul_right w (by positivity)

theorem all_sizes (last : Ends t a) (start : ∀ i : Fin (t+1),
    1000 * level t 17 a i.val ≤ 1209 * level t 16 a i.val)
    (small : ∀ j : Fin 17, Bound (2*t+j.val) (total t j.val a) b)
    (d : ℕ) : Bound (2*t+d) (total t d a) b := by
  by_cases hd : 16 ≤ d
  · induction d, hd using Nat.le_induction with
    | base => exact small ⟨16,by decide⟩
    | succ d h ih => exact next_bound ih (slow last start h)
  exact small ⟨d,by omega⟩

end Mettapedia.Combinatorics.WitnessRigidity.LayerRate
