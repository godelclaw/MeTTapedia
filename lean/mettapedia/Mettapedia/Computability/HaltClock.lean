import Mathlib.Computability.TuringMachine.Computable

/-!
# Clocking a partial transition without losing an early terminal state
-/

namespace Mettapedia.Computability.Halt

open Turing StateTransition
variable {C : Type*} {step : C → Option C} {c z : C} {m : ℕ}


/-- Run at most the specified number of ordinary steps and hold the final state. -/
def clock (step : C → Option C) : ℕ → C → C
  | 0, c => c
  | n+1, c => match step c with
    | none => c
    | some u => clock step n u

def reached (step : C → Option C) (m : ℕ) (c : C) :
    EvalsToInTime step c (some (clock step m c)) m := by
  induction m generalizing c with
  | zero => exact EvalsToInTime.refl step c
  | succ m ih =>
    rw [clock]
    cases h : step c with
    | none => exact ⟨⟨0,rfl⟩,Nat.zero_le _⟩
    | some u =>
      have first : EvalsToInTime step c (some u) 1 := ⟨⟨1,h⟩,le_rfl⟩
      exact EvalsToInTime.trans _ _ _ _ _ _ first (ih u)

theorem hold (hz : step z = none) (m : ℕ) : clock step m z = z := by
  cases m <;> simp [clock,hz]

theorem dead (step : C → Option C) (m : ℕ) :
    (flip Bind.bind step)^[m] (none : Option C) = none := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih]
    rfl

theorem last (hz : step z = none) {n : ℕ}
    (h : (flip Bind.bind step)^[n] (some c) = some z) (le : n ≤ m) :
    clock step m c = z := by
  induction n generalizing c m with
  | zero =>
    have he : c = z := Option.some.inj h
    exact he.symm ▸ hold hz m
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Function.iterate_succ_apply] at h
      change (flip Bind.bind step)^[n] (step c) = some z at h
      rw [clock]
      cases he : step c with
      | none => rw [he,dead] at h; contradiction
      | some u => exact ih (by rwa [he] at h) (Nat.le_of_succ_le_succ le)

theorem terminal_iff (hz : step z = none) :
    Nonempty (EvalsToInTime step c (some z) m) ↔ clock step m c = z := by
  constructor
  · rintro ⟨h⟩
    exact last hz h.evals_in_steps h.steps_le_m
  intro h
  rw [← h]
  exact ⟨reached _ _ _⟩

end Mettapedia.Computability.Halt
