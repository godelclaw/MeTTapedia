import Mettapedia.Combinatorics.WitnessRigidity.PairGroundDeficit

/-!
# Charging missing replacements against the integer loss of capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

def paid (t D : ℕ) (Z : Finset I) := D - (t+Z.card)

def total (G : Finset (Finset I)) (C : Finset I → Finset I) (t D : ℕ) :=
  ∑ A ∈ G, paid t D (C A)

def loss (G : Finset (Finset I)) (C : Finset I → Finset I) (t D : ℕ) :=
  peak t D - total G C t D

def norm (t : ℕ) := 4^(t+1) * t.factorial

theorem norm_pos (t : ℕ) : 0 < norm t := by unfold norm; positivity

theorem peak_lower (hd : 4*(t+1) ≤ D) : D^(t+1) ≤ norm t * peak t D := by
  let m := D/2
  have hh : D ≤ 4*(m+1-t) := by unfold m; omega
  have ha := Nat.pow_le_pow_left hh t
  rw [mul_pow] at ha
  have hb := Nat.pow_sub_le_descFactorial m t
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hb
  calc
    _ ≤ 4^t * (t.factorial * m.choose t) * (4*(D-m)) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (ha.trans (Nat.mul_le_mul_left _ hb)) (by unfold m; omega)
    _ = norm t * gain t D m := by rw [norm,gain,pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (gain_le ..)

theorem Rows.total_le (h : Rows G C t D) : total G C t D ≤ peak t D := by
  refine h.toPairs.peak _ h.size fun A ha => ?_
  unfold paid
  have := h.budget _ ha
  omega

theorem Rows.balance (h : Rows G C t D) : loss G C t D + total G C t D = peak t D :=
  Nat.sub_add_cancel h.total_le

theorem paid_le (t D : ℕ) (Z : Finset I) :
    (paid t D Z:ℝ) ≤ weight t Z.card * peak t D := by
  have he := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
    (gain_le t D (t+Z.card))) (weight_pos t Z.card).le
  rwa [gain,Nat.cast_mul,← mul_assoc,weight_eq,one_mul] at he

theorem Rows.unspent (h : Rows G C t D) :
    (1 - ∑ B ∈ G, weight t (C B).card) * (peak t D:ℝ) ≤ loss G C t D := by
  have he := sum_le_sum (s := G) fun A _ => paid_le t D (C A)
  rw [← sum_mul,← Nat.cast_sum] at he
  rw [loss,Nat.cast_sub h.total_le,sub_mul,one_mul]
  exact sub_le_sub_left he _

theorem misses_price (h : Rows G C t D) :
    (misses G C:ℝ) * (oneOrder (t+1) (stops t*D) * peak t D) ≤
      2 * ((t+1:ℕ):ℝ) * loss G C t D := by
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (deficit h) (Nat.cast_nonneg (peak t D))).trans ?_
  rw [mul_assoc (2 * _)]
  exact mul_le_mul_of_nonneg_left h.unspent (by positivity)

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
