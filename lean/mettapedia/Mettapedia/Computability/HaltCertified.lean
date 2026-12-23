import Mettapedia.Computability.HaltProfile

/-!
# On a certified computation only the stop flag and output stack need to be read
-/

namespace Mettapedia.Computability.Halt

open Turing StateTransition
variable {tm : FinTM2} {c : tm.Cfg} {s : List (tm.Γ tm.k₁)}
  {l : List (tm.Γ tm.k₀)} {m : ℕ}


/-- The weaker observation discards all other fields. -/
def project (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (m : ℕ) :=
  let c := cutoff tm l m
  if c.l.isNone then some (c.stk tm.k₁) else none

/-- An eventual clean output pins down the exact first stop. -/
theorem first_stop (h : TM2OutputsInTime tm l (some s) m) (t : ℕ) :
    (cutoff tm l t).l = none ↔ h.steps ≤ t := by
  constructor
  · intro hs
    by_contra! hlt
    let r := reached tm.step t (initList tm l)
    have hnone : (flip Bind.bind tm.step)^[h.steps] (some (initList tm l)) = none :=
      absorbing (terminal.mpr hs) r.evals_in_steps (r.steps_le_m.trans_lt hlt)
    have he : (flip Bind.bind tm.step)^[h.steps] (some (initList tm l)) =
        some (haltList tm s) := h.evals_in_steps
    rw [he] at hnone
    contradiction
  intro ht
  have he : cutoff tm l t = haltList tm s :=
    last (terminal.mpr rfl) h.evals_in_steps ht
  rw [he]
  rfl

theorem project_eq (h : TM2OutputsInTime tm l (some s) m) (t : ℕ) :
    project tm l t = if h.steps ≤ t then some s else none := by
  unfold project
  dsimp only
  by_cases ht : h.steps ≤ t
  · have he : cutoff tm l t = haltList tm s :=
      last (terminal.mpr rfl) h.evals_in_steps ht
    rw [he,output,ite_eq_left ht]
    rfl
  have hn := mt (first_stop h t).mp ht
  simp [hn,ht]

theorem discard (h : TM2OutputsInTime tm l (some s) m)
    {initial : tm.σ → Bool} (hi : ∀ v, initial v = true ↔ v = tm.initialState) (t : ℕ) :
    read tm initial l t = project tm l t := by
  rw [project_eq h]
  split
  next ht => exact (emit_iff hi).mpr (last (terminal.mpr rfl) h.evals_in_steps ht)
  next ht =>
    have hn := mt (first_stop h t).mp ht
    simp [read,emit,hn]

end Mettapedia.Computability.Halt
