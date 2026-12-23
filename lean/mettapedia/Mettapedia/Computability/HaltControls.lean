import Mettapedia.Computability.HaltProfile

/-!
# Three one-step runs with the same projected output
-/

namespace Mettapedia.Computability.Halt

open Turing StateTransition


/-- Two Boolean stacks. The program leaves both alone, sets its internal state and halts. -/
def probe (v : Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := .load (fun _ => v) .halt

theorem projected (v : Bool) (x : List Bool) :
    (cutoff (probe v) x 1).l = none ∧ (cutoff (probe v) x 1).stk true = [] :=
  ⟨rfl,rfl⟩

theorem clean : Nonempty (TM2OutputsInTime (probe false) [] (some []) 1) :=
  at_cutoff.mpr (by rw [fields]; exact ⟨rfl,rfl,by intro k hk; cases k; exact rfl; exact (hk rfl).elim,rfl⟩)

theorem dirty_stack : ¬ Nonempty (TM2OutputsInTime (probe false) [false] (some []) 1) := by
  intro h
  have he : [false] = ([] : List Bool) :=
    (fields.mp (at_cutoff.mp h)).2.2.1 false (by change false ≠ true; decide)
  contradiction

theorem dirty_state : ¬ Nonempty (TM2OutputsInTime (probe true) [] (some []) 1) := by
  intro h
  have he : true = false := (fields.mp (at_cutoff.mp h)).2.1
  contradiction

theorem early_and_late :
    profile (probe false) Bool.not [] 0 = (false,none) ∧
    profile (probe false) Bool.not [] 1 = (true,some []) ∧
    profile (probe false) Bool.not [] 4 = (true,some []) ∧
    profile (probe false) Bool.not [false] 1 = (true,none) ∧
    profile (probe true) Bool.not [] 1 = (true,none) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Mettapedia.Computability.Halt
