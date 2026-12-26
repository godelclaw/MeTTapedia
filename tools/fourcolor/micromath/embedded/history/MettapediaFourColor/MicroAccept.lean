import MettapediaFourColor.MicroCache

/-!
# Recover a logical producer from an executable acceptance

The executable check starts each module from the very same state.
Its last instruction has to write a slot and that slot must contain
the requested conclusion in the starting vocabulary.
-/

namespace FourColor.MicroLink

open Mettapedia.Languages.Micromath
open InstructionSemantics PersistentReplay ModelExtension
open Mettapedia.GSLT.Compilation.Correctness.SetHistory

set_option autoImplicit false


def accept (s : State) (ops : Source) (target : Nat) : Bool :=
  match ops.getLast? >>= written, replayOps s ops with
  | some d, some t => decide (target ≤ s.frontier ∧ t.slot d = conclusion target)
  | _, _ => false

theorem approved {s : State} {ops : Source} {target : Nat}
    (ok : accept s ops target = true) :
    ∃ p : Producer s, p.log.map Prod.fst = ops ∧ p.goal = target := by
  unfold accept at ok
  rw [replayOps_eq] at ok
  cases last : ops.getLast? >>= written with
  | none => simp [last] at ok
  | some d =>
    cases run : ops.foldlM step s with
    | none => simp [last,run] at ok
    | some t =>
      simp [last,run] at ok
      obtain ⟨es,r,eq⟩ := log_of_run run
      have endAt : Last es d := by
        rw [← eq] at last
        rcases List.eq_nil_or_concat es with emp|⟨before,⟨op,e⟩,eq'⟩
        · simp [emp] at last
        rw [List.concat_eq_append] at eq'
        exact ⟨before,op,e,eq',by simpa [eq'] using last⟩
      exact ⟨⟨es,t,d,target,r,endAt,ok.2,ok.1⟩,eq,rfl⟩

def accepts (s : State) : List Source → List Nat → Bool
  | [], [] => true
  | x :: xs, k :: ks => accept s x k && accepts s xs ks
  | _, _ => false

theorem producers {s : State} {parts : List Source} {goals : List Nat}
    (ok : accepts s parts goals = true) :
    ∃ ps : List (Producer s), sources ps = parts ∧ ps.map Producer.goal = goals := by
  induction parts generalizing goals with
  | nil =>
    cases goals with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons => contradiction
  | cons x xs ih =>
    cases goals with
    | nil => contradiction
    | cons k ks =>
      simp only [accepts,Bool.and_eq_true] at ok
      obtain ⟨p,a,b⟩ := approved ok.1
      obtain ⟨ps,c,d⟩ := ih ok.2
      exact ⟨p :: ps,by simp [sources] at c ⊢; exact ⟨a,c⟩, by simp [b,d]⟩

def shared (s : State) (i : Nat) : Option Claim :=
  if i < 190 then some (s.slot i)
  else if 193 ≤ i then
    ([70,115,141,168,182][i - 193]?).map conclusion
  else none

theorem shared_eq {s : State} {ps : List (Producer s)}
    (e : ps.map Producer.goal = [70,115,141,168,182]) :
    ports junctionLayout s ps = shared s := by
  funext i
  simp [ports,shared,junctionLayout,← e,List.getElem?_map,Function.comp_def]
  rfl

end FourColor.MicroLink
