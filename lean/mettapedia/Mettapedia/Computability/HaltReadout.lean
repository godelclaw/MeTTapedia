import Mettapedia.Computability.HaltFields

/-!
# Output recovery without equality tests on stack symbols
-/

namespace Mettapedia.Computability.Halt

open Turing StateTransition
variable {tm : FinTM2} {c : tm.Cfg} {s : List (tm.Γ tm.k₁)}
  {l : List (tm.Γ tm.k₀)} {m : ℕ}


def clear (tm : FinTM2) (c : tm.Cfg) : Bool :=
  let _ := tm.kFin
  decide (∀ k, k ≠ tm.k₁ → (c.stk k).isEmpty = true)

theorem clear_iff : clear tm c = true ↔ Clear tm c := by
  simp [clear,Clear]

/-- Supply a test for the initial internal state. No stack alphabet needs decidable equality. -/
def emit (tm : FinTM2) (initial : tm.σ → Bool) (c : tm.Cfg) : Option (List (tm.Γ tm.k₁)) :=
  if c.l.isNone && initial c.var && clear tm c then some (c.stk tm.k₁) else none

def read (tm : FinTM2) (initial : tm.σ → Bool) (l : List (tm.Γ tm.k₀)) (m : ℕ) :=
  emit tm initial (cutoff tm l m)

variable {initial : tm.σ → Bool}

theorem emit_iff (hi : ∀ v, initial v = true ↔ v = tm.initialState) :
    emit tm initial c = some s ↔ c = haltList tm s := by
  rw [fields]
  simp [emit,ite_eq_iff,clear_iff,hi,and_assoc]

theorem read_iff (hi : ∀ v, initial v = true ↔ v = tm.initialState) :
    read tm initial l m = some s ↔ Nonempty (TM2OutputsInTime tm l (some s) m) :=
  (emit_iff hi).trans at_cutoff.symm

/-- Recover an actual step count and the original evaluation proof from successful readout. -/
def witness (hi : ∀ v, initial v = true ↔ v = tm.initialState)
    (h : read tm initial l m = some s) : TM2OutputsInTime tm l (some s) m := by
  have he := (emit_iff hi).mp h
  change EvalsToInTime tm.step (initList tm l) (some (haltList tm s)) m
  rw [← he]
  exact reached _ _ _

/-- Testing the initial state is also necessary for any correct readout on all configurations. -/
theorem state_test (p : tm.Cfg → Option (List (tm.Γ tm.k₁)))
    (hp : ∀ z w, p z = some w ↔ z = haltList tm w) :
    ∃ check : tm.σ → Bool, ∀ v, check v = true ↔ v = tm.initialState := by
  let z (v : tm.σ) : tm.Cfg := ⟨none,v,fun _ => []⟩
  refine ⟨fun v => (p (z v)).isSome,?_⟩
  intro v
  constructor
  · intro h
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp h
    exact (fields.mp ((hp _ _).mp hw)).2.1
  intro h
  exact Option.isSome_iff_exists.mpr ⟨[],(hp _ _).mpr
    (fields.mpr ⟨rfl,h,fun _ _ => rfl,rfl⟩)⟩

end Mettapedia.Computability.Halt
