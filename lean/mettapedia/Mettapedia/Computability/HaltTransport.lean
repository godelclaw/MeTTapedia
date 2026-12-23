import Mettapedia.Computability.HaltCertified
import Mettapedia.Computability.HaltControls

/-!
# Precisely when the projected stack is enough, and the certified time bound
-/

namespace Mettapedia.Computability.Halt

open Turing StateTransition


/-- For one input, projection works at every cutoff exactly when every reachable
halt has the required internal state and empty non-output stacks. -/
theorem projection_iff (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    (∀ t w, project tm l t = some w ↔ Nonempty (TM2OutputsInTime tm l (some w) t)) ↔
      ∀ t, (cutoff tm l t).l = none →
        (cutoff tm l t).var = tm.initialState ∧ Clear tm (cutoff tm l t) := by
  constructor
  · intro h t ht
    have hh : project tm l t = some ((cutoff tm l t).stk tm.k₁) := by simp [project,ht]
    have he := fields.mp (at_cutoff.mp ((h _ _).mp hh))
    exact ⟨he.2.1,he.2.2.1⟩
  intro h t w
  rw [at_cutoff,fields]
  by_cases ht : (cutoff tm l t).l = none
  · obtain ⟨hv,hc⟩ := h t ht
    simp [project,ht,hv,hc]
  simp [project,ht]

variable {A B I O : Type} {ea : A → List I} {eb : B → List O} {f : A → B}

/-- Takes only a machine, its alphabet equivalences, an encoded input and a deadline.
No correctness proof, time function, internal-state test, or symbol comparison is supplied. -/
def reply (a : TM2ComputableAux I O) (input : List I) (t : ℕ) : Option (List O) :=
  (project a.tm (input.map a.inputAlphabet.invFun) t).map (List.map a.outputAlphabet)

theorem exact_reply (a : TM2ComputableInTime ea eb f) (x : A) (t : ℕ) :
    reply a.toTM2ComputableAux (ea x) t =
      if (a.outputsFun x).steps ≤ t then some (eb (f x)) else none := by
  unfold reply
  rw [project_eq (a.outputsFun x)]
  split
  · simp [List.map_map,Function.comp_def,Equiv.invFun_as_coe]
  rfl

theorem eventual (a : TM2ComputableInTime ea eb f) (x : A) (t : ℕ)
    (ht : a.time (ea x).length ≤ t) :
    reply a.toTM2ComputableAux (ea x) t = some (eb (f x)) := by
  rw [exact_reply,ite_eq_left ((a.outputsFun x).steps_le_m.trans ht)]

theorem separation :
    (project (probe false) [false] 1 = some [] ∧
      ¬ Nonempty (TM2OutputsInTime (probe false) [false] (some []) 1)) ∧
    (project (probe true) [] 1 = some [] ∧
      ¬ Nonempty (TM2OutputsInTime (probe true) [] (some []) 1)) :=
  ⟨⟨rfl,dirty_stack⟩,⟨rfl,dirty_state⟩⟩

end Mettapedia.Computability.Halt
