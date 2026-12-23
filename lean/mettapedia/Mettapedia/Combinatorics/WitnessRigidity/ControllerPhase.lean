import Mettapedia.Combinatorics.WitnessRigidity.ControllerDelay

/-!
# A pure timer and no other memory

When p < 2^m the shortest successful length is p − 1 plus the
smallest power of two covering 2^m − p, provided that power is
strictly below 2^m. A longer timer can therefore take longer.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open Finset Controller Controller.Clock
variable {m p b : ℕ}

theorem pure_timer (hm : 0 < m) (hp : 0 < p) (short : p < 2^m) :
    (∃ (K : Clock p 1 (Fin m)) (n : ℕ), n ≤ b ∧ timed K n) ↔
      ∃ k < m, 2^m ≤ p + 2^k ∧ p + 2^k ≤ b+1 := by
  rw [timed_iff hm hp (by decide)]
  unfold feasible
  rw [mul_one]
  constructor
  · rintro ⟨le,small|⟨P,Q,pos,sub,fits,div,cost,room⟩⟩
    · exact ⟨0,hm,by omega,by omega⟩
    have eq : P = p := le_antisymm fits (Nat.le_of_dvd (by omega) div)
    subst P
    have lo := low_le pos
    have lt : orderTwo Q < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lo.trans_lt (by omega))
    have top : low Q ∣ 2^m := pow_dvd_pow _ lt.le
    have gap := Nat.le_of_dvd (show 0 < 2^m-Q by omega) (Nat.dvd_sub top (low_dvd Q))
    refine ⟨orderTwo Q,lt,?_,?_⟩
    · change 2^m ≤ p + low Q
      omega
    change p + low Q ≤ b+1
    omega
  · rintro ⟨k,lt,lower,upper⟩
    let Q := 2^m-2^k
    have pos : 0 < Q := Nat.sub_pos_of_lt
      ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr lt)
    have div : 2^k ∣ Q := Nat.dvd_sub (pow_dvd_pow _ lt.le) (dvd_refl _)
    have lo : 2^k ≤ low Q :=
      Nat.pow_le_pow_right (by decide) ((dvd_order pos).mp div)
    exact ⟨by omega,.inr ⟨p,Q,pos,by omega,le_rfl,dvd_refl _,by omega,by omega⟩⟩

theorem rising_time (hm : 0 < m) (half : 2^m ≤ p) (lt : p < 2^m + 2^(m-1)) :
    (∃ (K : Clock p 1 (Fin (m+1))) (n : ℕ), n ≤ b ∧ timed K n) ↔
      p + 2^m ≤ b+1 := by
  have two : 2^(m+1) = 2^m + 2^m := by rw [pow_succ,mul_two]
  have pos := Nat.two_pow_pos m
  have prev : 2^m = 2^(m-1) + 2^(m-1) := by
    conv => lhs; rw [← Nat.sub_add_cancel hm,pow_succ,mul_two]
  rw [pure_timer (by omega) (by omega) (by omega)]
  constructor
  · rintro ⟨k,klt,lo,hi⟩
    by_cases e : k = m
    · rwa [e] at hi
    have : 2^k ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro le
    exact ⟨m,by omega,by omega,le⟩

theorem reset_time (hm : 0 < m) :
    ∃ (K : Clock (2^m + 2^(m-1)) 1 (Fin (m+1))) (n : ℕ),
      n ≤ 2^(m+1)-1 ∧ timed K n := by
  have two : 2^(m+1) = 2^m + 2^m := by rw [pow_succ,mul_two]
  have prev : 2^m = 2^(m-1) + 2^(m-1) := by
    conv => lhs; rw [← Nat.sub_add_cancel hm,pow_succ,mul_two]
  have := Nat.two_pow_pos m
  apply (pure_timer (by omega) (by omega) (by omega)).mpr
  exact ⟨m-1,by omega,by omega,by omega⟩

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
