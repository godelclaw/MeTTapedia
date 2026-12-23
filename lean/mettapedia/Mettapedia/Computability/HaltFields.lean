import Mettapedia.Computability.HaltAbsence

/-!
# Which fields count as an output?
-/

namespace Mettapedia.Computability.Halt

open Turing StateTransition
variable {tm : FinTM2} {c : tm.Cfg} {s : List (tm.Γ tm.k₁)}
  {l : List (tm.Γ tm.k₀)} {m : ℕ}


theorem terminal : tm.step c = none ↔ c.l = none := by
  rcases c with ⟨l,v,S⟩
  cases l with
  | none => exact iff_of_true rfl rfl
  | some _ => simp [FinTM2.step]

theorem output : (haltList tm s).stk tm.k₁ = s := by simp [haltList]

theorem empty {k : tm.K} (hk : k ≠ tm.k₁) : (haltList tm s).stk k = [] := by
  simp [haltList,hk]

def Clear (tm : FinTM2) (c : tm.Cfg) := ∀ k, k ≠ tm.k₁ → c.stk k = []

theorem fields :
    c = haltList tm s ↔ c.l = none ∧ c.var = tm.initialState ∧
      Clear tm c ∧ c.stk tm.k₁ = s := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,fun _ => empty,output⟩
  rintro ⟨hl,hv,hk,ho⟩
  have he : c.stk = (haltList tm s).stk := by
    funext k
    by_cases h : k = tm.k₁
    · subst k
      exact ho.trans output.symm
    exact (hk _ h).trans (empty h).symm
  rcases c with ⟨l,v,S⟩
  dsimp only at hl hv he
  rw [hl,hv,he]
  rfl

def cutoff (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (m : ℕ) :=
  clock tm.step m (initList tm l)

theorem at_cutoff :
    Nonempty (TM2OutputsInTime tm l (some s) m) ↔ cutoff tm l m = haltList tm s :=
  terminal_iff (terminal.mpr rfl : tm.step (haltList tm s) = none)

theorem absent :
    Nonempty (TM2OutputsInTime tm l none (m+1)) ↔ (cutoff tm l m).l = none :=
  none_iff.trans terminal

theorem absent_zero : ¬ Nonempty (TM2OutputsInTime tm l none 0) := none_zero

theorem raw_expired (h : TM2OutputsInTime tm l (some s) m) (he : h.steps < m) :
    (flip Bind.bind tm.step)^[m] (some (initList tm l)) = none :=
  absorbing (terminal.mpr rfl : tm.step (haltList tm s) = none) h.evals_in_steps he

end Mettapedia.Computability.Halt
