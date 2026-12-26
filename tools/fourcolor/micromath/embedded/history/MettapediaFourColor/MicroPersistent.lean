import MettapediaFourColor.MicroConsumer

/-!
# The composite as a persistent proof with explicit citations

Recover the complete log from the same sequence of logical
instructions. All scratch slots initially cite a single occurrence
of the zero projection. The final claim in the starting vocabulary
holds in every model of the starting snapshot.
-/

namespace FourColor.MicroLink

open Mettapedia.Languages.Micromath
open InstructionSemantics PersistentReplay ModelExtension
open Mettapedia.GSLT.Compilation.Correctness.SetHistory

set_option autoImplicit false

variable {L : Layout} {s t : State} {ps : List (Producer s)}
    {tail : List Instruction} {q : Table} {dst : Nat} {goal : Claim}

theorem log_of_run (run : tail.foldlM step s = some t) :
    ∃ log : Log, Trace s log t ∧ log.map Prod.fst = tail := by
  induction tail generalizing s with
  | nil => cases run; exact ⟨_,.stop,rfl⟩
  | cons op es ih =>
    cases h : step s op with
    | none => simp [h] at run
    | some m =>
      obtain ⟨log,r,e⟩ := ih (s := m) (by simpa [h] using run)
      exact ⟨_,.next h r,by simp [e]⟩

def history (L : Layout) (s : State) :=
  (List.range (L.count + 1)).map fun i => some (s.slot i)

theorem addresses (h : Start L s) :
    Addresses (history L s) (fun i => min i L.count) s := by
  intro i
  have lt : min i L.count < L.count + 1 := Nat.lt_succ_of_le (min_le_right _ _)
  have eq : s.slot (min i L.count) = s.slot i := by
    rcases Nat.le_total i L.count with le|le
    · rw [min_eq_left le]
    rw [min_eq_right le,h.defaultSlot _ le,h.defaultSlot _ le_rfl]
  simp [history,lt,eq]

theorem persistent (h : Start L s) (fit : L.count + 3 + ps.length < L.first)
    (e : suffix (ports L s ps) tail = some q) (out : q dst = some goal) :
    ∃ (log : Log) (t : State), log.map Prod.fst = program L ps tail ∧
      Trace s log t ∧ t.slot dst = goal ∧
      ∀ C : Carrier Claim, Cited Apply C s.frontier (history L s)
        (events (fun i => min i L.count) (history L s).length log) t.frontier := by
  obtain ⟨v,run,ok⟩ := compose h fit (consumer e out)
  obtain ⟨es,r,eq⟩ := log_of_run run
  exact ⟨es,v,eq,r,ok,fun C => (replay_iff C (addresses h) _ _).mpr ⟨v,r,rfl⟩⟩

theorem sound {D : Type*} {base : Assignment D}
    (h : Start L s) (fit : L.count + 3 + ps.length < L.first)
    (e : suffix (ports L s ps) tail = some q) (out : q dst = some goal)
    (v : Valid s base) (old : Bounded s.frontier goal) : Holds base goal := by
  obtain ⟨_,logEnd,_,r,res,_⟩ := persistent h fit e out
  obtain ⟨model,agree,valid⟩ := run_extends (fun _ => base 0) _ v (trace_run r)
  have done : Holds model goal := valid.slots _ ⟨dst,res⟩ model (fun _ _ => rfl)
  obtain ⟨i,j,k,l⟩ := old
  unfold Holds at done
  rw [agree _ i,agree _ j,agree _ k,agree _ l] at done
  exact done

end FourColor.MicroLink
