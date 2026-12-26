import Std.Data.HashMap
import MettapediaFourColor.MicroCompile

/-!
# Replay using a sparse table of current claims

Use the original step function. Materialize the destination so
that probing an old slot need not scan all intervening updates.
-/

namespace FourColor.MicroLink

open Mettapedia.Languages.Micromath
open InstructionSemantics PersistentReplay ModelExtension
open Mettapedia.GSLT.Compilation.Correctness.SetHistory

set_option autoImplicit false


structure Store where
  frontier : Nat
  slots : Std.HashMap Nat Claim

def load (s : State) (a : Store) : State :=
  ⟨a.frontier,fun i => a.slots[i]?.getD (s.slot i)⟩

def cacheStep (s : State) (a : Store) (op : Instruction) : Option Store := do
  let t ← step (load s a) op
  let slots := match written op with
    | none => a.slots
    | some d => a.slots.insert d (t.slot d)
  return ⟨t.frontier,slots⟩

theorem cached (s : State) (a : Store) (op : Instruction) :
    (cacheStep s a op).map (load s) = step (load s a) op := by
  unfold cacheStep
  cases h : step (load s a) op with
  | none => rfl
  | some t =>
    suffices eq : (fun i => (match written op with
        | none => a.slots
        | some d => a.slots.insert d (t.slot d))[i]?.getD (s.slot i)) = t.slot by
      exact congrArg some (congrArg (State.mk t.frontier) eq)
    funext j
    cases e : written op with
    | none => exact (untouched h (by simp [e])).symm
    | some d =>
      by_cases hj : d = j
      · subst j; simp
      simp only [Std.HashMap.getElem?_insert,beq_iff_eq,ite_eq_right hj]
      exact (untouched h (by simp [e,hj])).symm

def replayOps (s : State) (ops : Source) : Option State :=
  (ops.foldlM (cacheStep s) ⟨s.frontier,∅⟩).map (load s)

theorem replayOps_eq (s : State) (ops : Source) :
    replayOps s ops = ops.foldlM step s := by
  have aux (a : Store) :
      (ops.foldlM (cacheStep s) a).map (load s) = ops.foldlM step (load s a) := by
    induction ops generalizing a with
    | nil => rfl
    | cons o es ih =>
      rw [List.foldlM_cons,List.foldlM_cons,← cached s a o]
      cases cacheStep s a o with
      | none => rfl
      | some b => exact ih b
  have emp : load s ⟨s.frontier,∅⟩ = s := by simp [load]
  rw [replayOps,aux,emp]

end FourColor.MicroLink
