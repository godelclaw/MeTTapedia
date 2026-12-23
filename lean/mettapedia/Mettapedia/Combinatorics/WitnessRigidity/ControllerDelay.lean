import Mettapedia.Combinatorics.WitnessRigidity.ControllerFrontier

/-!
# Exact memory without a deadline

At any period P covering at least half the binary cycle we can take
Q to be that half. This gives a sufficient time budget for every
table large enough to win.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open Finset Controller Controller.Clock

variable {m p r P : ℕ}

theorem delayed (hm : 0 < m) (room : 2^(m-1) ≤ P) (fits : P ≤ p*r) (div : p ∣ P) :
    ∃ (K : Clock p r (Fin m)) (n : ℕ), n ≤ P + (2^(m-1)-1) ∧ timed K n := by
  let H := 2^(m-1)
  have pos : 0 < H := Nat.two_pow_pos _
  have half : 2^m = H+H := by
    conv => lhs; rw [← Nat.sub_add_cancel hm,pow_succ,mul_two]
  change H ≤ P at room
  have prod : 0 < p*r := by omega
  have lowH : low H = H := by simp [low,orderTwo,H,Nat.prime_two.factorization_pow]
  apply (timed_iff hm (Nat.pos_of_mul_pos_right prod) (Nat.pos_of_mul_pos_left prod)).mpr
  change feasible p r (2^m-1) (P + (H-1))
  exact ⟨by omega,.inr ⟨P,H,pos,room,fits,div,by omega,by omega⟩⟩

theorem eventual (hm : 0 < m) :
    (∃ (K : Clock p r (Fin m)) (n : ℕ), timed K n) ↔ 2^(m-1) ≤ p*r := by
  constructor
  · rintro ⟨K,n,h⟩
    exact clock_lower hm K h
  · intro le
    obtain ⟨K,n,_,h⟩ := delayed hm le le_rfl (dvd_mul_right ..)
    exact ⟨K,n,h⟩

theorem three_phases :
    (∃ K : Clock 3 3 (Fin 4), timed K 16) ∧
    ¬ ∃ (K : Clock 3 3 (Fin 4)) (n : ℕ), n < 16 ∧ timed K n := by
  have slow : ¬ ∃ K : Clock 3 3 (Fin 4), timed K (2^4-1) := by
    rw [deadline (by decide) (by decide) (by decide)]
    have l : low 3 = 1 := by
      have := exact_order (n := 3) (k := 0) (by decide) (by decide) (by decide)
      simp [low,this]
    rw [l]
    decide
  have any : ∀ (K : Clock 3 3 (Fin 4)) (n : ℕ), timed K n → 16 ≤ n := by
    intro K n ok
    have := steps_needed K.next K.out ok
    have := value_full 4
    by_contra! h
    exact slow ⟨K,by rwa [show 2^4-1 = n by omega]⟩
  obtain ⟨K,n,le,h⟩ := delayed (p := 3) (r := 3) (P := 9) (m := 4)
    (by decide) (by decide) le_rfl (by decide)
  refine ⟨⟨K,by rwa [show 16 = n by have := any K n h; omega]⟩,?_⟩
  rintro ⟨B,k,lt,ok⟩
  exact lt.not_ge (any B k ok)

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
