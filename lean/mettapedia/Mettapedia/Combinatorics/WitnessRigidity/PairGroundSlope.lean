import Mettapedia.Combinatorics.WitnessRigidity.PairGroundOutside

/-!
# An integer decrease of the load beyond the last maximizer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

theorem binom_linear (h : 0 < k) (hm : k < m) : m ≤ m.choose k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  induction m, hm using Nat.le_induction with
  | base => exact (Nat.choose_succ_self_right _).ge
  | succ m hm ih =>
    rw [Nat.choose_succ_succ]
    have := Nat.choose_pos (show k ≤ m by omega)
    omega

theorem Large.pivot_low (h : Large t b D) : 2*b ≤ pivot t D := by
  rw [pivot_iff]
  have hu := h.low
  have hh := Nat.mul_le_mul_right b (show 4 ≤ 8*norm t by have := norm_pos t; omega)
  have := Nat.mul_le_mul_left t (show 4*b ≤ D by omega)
  nlinarith [h.two]

theorem slope_step (ht : 2 ≤ t) (hk : t ≤ m)
    (hp : pivot t D ≤ m) (hm : m < D) :
    t * gain t D (m+1) + m ≤ t * gain t D m := by
  have hh : t*(D+1) < (t+1)*(m+1) := by
    by_contra! h
    have := pivot_iff.mpr h
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hu := Nat.add_one_mul_choose_eq m k
  rw [Nat.choose_succ_succ'] at hu
  have hl := binom_linear (show 0 < k by omega) (show k < m by omega)
  have hv := Nat.mul_le_mul_right (m.choose k) (show
    (k+1)*(m+1+r+1)+1 ≤ (k+1+1)*(m+1) from hh)
  rw [gain,gain,Nat.choose_succ_succ',
    show m.succ+r-(m+1) = r by omega,show m.succ+r-m = r+1 by omega]
  linarith

theorem Large.slope (h : Large t b D) (hp : pivot t D ≤ m) (hm : m ≤ D) :
    t * gain t D m + 2*b*(m-pivot t D) ≤ t * peak t D := by
  induction m, hp using Nat.le_induction with
  | base => simp [peak]
  | succ m hp ih =>
    have hh := h.pivot_low.trans hp
    have hl := slope_step h.two (show t ≤ m by have := h.start; omega) hp hm
    have he := ih (by omega)
    rw [show m.succ-pivot t D = m-pivot t D+1 by omega,mul_add,mul_one]
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
