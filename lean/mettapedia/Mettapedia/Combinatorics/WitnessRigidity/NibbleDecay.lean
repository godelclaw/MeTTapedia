import Mettapedia.Combinatorics.WitnessRigidity.NibbleSuccess

/-!
# A deterministic duration sufficient for an almost perfect matching
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


theorem target_pos (k t : ℕ) (ε : ℝ) : 0 < target k ε t := by
  induction t with
  | zero => exact zero_lt_one
  | succ t ih => exact mul_pos ih (exp_pos _)

theorem target_decrease (k t : ℕ) (he : 0 ≤ ε) :
    target k ε (t+1) ≤ target k ε t := by
  rw [target]
  have hh := (target_pos k t ε).le
  exact mul_le_of_le_one_right hh (decay_mem k he hh).2

theorem target_step (k t : ℕ) (ε : ℝ) :
    target k ε (t+1) * (1 + ε*(target k ε t)^(k-1)) ≤ target k ε t := by
  rw [add_comm (1:ℝ)]
  apply le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (target_pos k (t+1) ε).le)
  rw [target,decay,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem target_sum (hk : 0 < k) (he : 0 ≤ ε) (ha : 0 ≤ a)
    (hh : a ≤ target k ε t) :
    target k ε t + t*ε*a^k ≤ 1 := by
  induction t with
  | zero => simp [target]
  | succ t ih =>
    have hp := hh.trans (target_decrease k t he)
    have h₁ := mul_le_mul hh (pow_le_pow_left₀ ha hp (k-1))
      (by positivity) (target_pos k (t+1) ε).le
    rw [← pow_succ',Nat.sub_add_cancel hk] at h₁
    push_cast
    linarith [ih hp,mul_le_mul_of_nonneg_left h₁ he,target_step k t ε]

theorem target_small (hk : 0 < k) (he : 0 ≤ ε) (ha : 0 ≤ a)
    (hh : 1 ≤ t*ε*a^k) : target k ε t < a := by
  by_contra! h
  linarith [target_sum hk he ha h,target_pos k t ε]

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
