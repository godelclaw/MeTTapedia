import MettapediaFourColor.MicroAddress

/-!
# Each linked read sees the same earlier claim

Citations are evaluated before the marks change. The destination
may coincide with any number of the input slots. No step modifies
the snapshot or any earlier module's published conclusions.
-/

namespace FourColor.MicroLink

open Mettapedia.Languages.Micromath
open InstructionSemantics PersistentReplay ModelExtension
open Mettapedia.GSLT.Compilation.Correctness.SetHistory

set_option autoImplicit false

structure Mirrors (L : Layout) (w : Marks) (s t : State) : Prop where
  bound : L.bound ≤ s.frontier
  frontier : t.frontier = s.frontier + L.offset
  slots : ∀ i, t.slot (read L w i) = rename L (s.slot i)

variable {L : Layout} {w : Marks} {s s' t t' : State} {op : Instruction}

theorem reads (h : Mirrors L w s t) (op : Instruction) :
    (inputs (emit L w op)).map t.slot = ((inputs op).map s.slot).map (rename L) := by
  cases op with
  | «opaque» | define => rfl
  | infer o d => cases o <;> simp only [emit,relocate,inputs,List.map,h.slots]

theorem untouched (ok : step s op = some s') {i : Nat} (off : written op ≠ some i) :
    s'.slot i = s.slot i := by
  cases op with
  | «opaque» => cases ok; rfl
  | define f x y d =>
    have ne : i ≠ d := fun h => off (h ▸ rfl)
    simp only [step] at ok
    split at ok
    · cases ok; simp [ne]
    contradiction
  | infer o d =>
    have ne : i ≠ d := fun h => off (h ▸ rfl)
    cases e : o.result s.slot <;> simp [step,e] at ok
    subst s'
    simp [ne]

theorem outside (p : step t (emit L w op) = some t') :
    ∀ i, i < L.first → t'.slot i = t.slot i := by
  intro i lt
  apply untouched p
  rw [destination]
  cases written op with
  | none => simp
  | some d => simp; omega

theorem elsewhere {i : Nat} (off : written op ≠ some i) :
    read L (next w op) i = read L w i ∧
      written (emit L w op) ≠ some (read L w i) := by
  have sp := L.space
  rw [destination]
  unfold next
  cases h : written op with
  | none => simp
  | some d =>
    have ne : i ≠ d := fun e => off (by rw [e,h])
    simp only [read,Function.update_of_ne ne,Option.map]
    refine ⟨trivial,fun eq => ?_⟩
    have e := Option.some.inj eq
    split_ifs at e <;> omega

theorem increases {op : Instruction} {n z : Nat} {cs : List Claim} {e : Option Claim}
    (h : Apply op n cs z e) : n ≤ z := by
  cases h <;> omega

theorem simulate (h : Mirrors L w s t) (ok : step s op = some s') :
    ∃ t', step t (emit L w op) = some t' ∧
      (observed s' op).map (rename L) = observed t' (emit L w op) ∧
      Mirrors L (next w op) s' t' := by
  have rule := instruction_iff.mpr ⟨s',ok,rfl,rfl⟩
  have shifted := mapped L w h.bound rule
  rw [← h.frontier,← reads h] at shifted
  obtain ⟨u,run,top,obs⟩ := instruction_iff.mp shifted
  refine ⟨u,run,obs,?_,top.symm,?_⟩
  · exact h.bound.trans (increases rule)
  intro i
  by_cases hx : written op = some i
  · simp only [observed,destination,hx,Option.map,Option.some.injEq] at obs
    simpa [next,hx,read] using obs.symm
  obtain ⟨eq,ne⟩ := elsewhere (L := L) (w := w) hx
  rw [eq,untouched run ne,h.slots,untouched ok hx]

end FourColor.MicroLink
