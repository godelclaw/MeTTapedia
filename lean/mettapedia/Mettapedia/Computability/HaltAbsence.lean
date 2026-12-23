import Mettapedia.Computability.HaltClock

/-!
# The outer absent result is one transition later than the terminal configuration
-/

namespace Mettapedia.Computability.Halt

open Turing StateTransition
variable {C : Type*} {step : C → Option C} {c z : C} {m : ℕ}


theorem left_terminal {n : ℕ} (h : (flip Bind.bind step)^[n] (some c) = none)
    (le : n ≤ m + 1) : step (clock step m c) = none := by
  induction n generalizing c m with
  | zero => contradiction
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip Bind.bind step)^[n] (step c) = none at h
    cases he : step c with
    | none => rw [hold he]; exact he
    | some u =>
      rw [he] at h
      cases m with
      | zero =>
        have hh : n = 0 := by omega
        subst n
        contradiction
      | succ m =>
        rw [clock,he]
        exact ih h (Nat.le_of_succ_le_succ le)

theorem none_iff :
    Nonempty (EvalsToInTime step c none (m+1)) ↔ step (clock step m c) = none := by
  constructor
  · rintro ⟨h⟩
    exact left_terminal h.evals_in_steps h.steps_le_m
  intro h
  have final : EvalsToInTime step (clock step m c) none 1 := ⟨⟨1,h⟩,le_rfl⟩
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ (reached step m c) final⟩

theorem none_zero : ¬ Nonempty (EvalsToInTime step c none 0) := by
  rintro ⟨⟨⟨n,h⟩,hn⟩⟩
  have hh : n = 0 := Nat.eq_zero_of_le_zero hn
  subst n
  contradiction

theorem absorbing {n : ℕ} (hz : step z = none)
    (h : (flip Bind.bind step)^[n] (some c) = some z) (le : n < m) :
    (flip Bind.bind step)^[m] (some c) = none := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
  rw [hk,Nat.add_comm,Function.iterate_add_apply,Function.iterate_succ_apply',h]
  change (flip Bind.bind step)^[k] (step z) = none
  rw [hz,dead]

end Mettapedia.Computability.Halt
