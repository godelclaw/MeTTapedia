import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesForced

/-!
# Integer estimates for near-extremal width-constrained rewritings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

variable {s h e : ℕ}

theorem power_change (x d b : ℕ) :
    (x+d)^(b+1) ≤ x^(b+1)+(b+1)*d*(x+d)^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    calc
      _ = (x+d)^(b+1)*x + (x+d)^(b+1)*d := by rw [pow_succ _ (b+1),mul_add]
      _ ≤ (x^(b+1)+(b+1)*d*(x+d)^b)*x + (x+d)^(b+1)*d :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ ≤ (x^(b+1)+(b+1)*d*(x+d)^b)*x + (x+d)^(b+1)*d +
          (b+1)*d*(x+d)^b*d := Nat.le_add_right ..
      _ = _ := by ring

theorem power_ratio (hb : 1 ≤ b) (x d q : ℕ) (hd : q*b*d ≤ x+d) :
    (q-1)*(x+d)^b ≤ q*x^b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  have he := Nat.mul_le_mul_left q (power_change x d k)
  rw [mul_add,← mul_assoc q,← mul_assoc q] at he
  have hh := Nat.mul_le_mul_right ((x+d)^k) hd
  rw [← pow_succ'] at hh
  rw [Nat.sub_mul,one_mul]
  simp only [Nat.succ_eq_add_one] at hh ⊢
  omega

theorem choose_ratio {q : ℕ} (hb : 1 ≤ b) (hs : b ≤ s) (hq : q*b*b ≤ s+1)
    (hu : a+b ≤ (s+1)*h) :
    (q-1)*(a+b).choose b ≤ q*(s.choose b*h^b) := by
  have he : (s+1-b)+b = s+1 := Nat.sub_add_cancel (by omega)
  have hd : q*b*b ≤ (s+1-b)+b := he.symm ▸ hq
  have hp := Nat.mul_le_mul_right (h^b) (power_ratio hb _ _ q hd)
  rw [he,mul_assoc,← mul_pow,mul_assoc q] at hp
  have hl := (Nat.descFactorial_le_pow (a+b) b).trans (Nat.pow_le_pow_left hu b)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hl
  have hr := Nat.pow_sub_le_descFactorial s b
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hr
  apply le_of_mul_le_mul_left _ (Nat.factorial_pos b)
  calc
    _ = (q-1)*(b.factorial*(a+b).choose b) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hl
    _ ≤ _ := hp
    _ ≤ _ := Nat.mul_le_mul_left q (Nat.mul_le_mul_right _ hr)
    _ = _ := by ring

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
