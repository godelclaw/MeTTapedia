import MettapediaFourColor.MicroAccept

/-!
# Junction composition at the measured addresses and module sizes

The hypotheses describe successful isolated producers in a common
challenge. The join uses twelve input slots, irrespective of how
other slots were used by the producers.
-/

namespace FourColor.MicroLink

open Mettapedia.Languages.Micromath
open InstructionSemantics PersistentReplay ModelExtension
open Mettapedia.GSLT.Compilation.Correctness.SetHistory

set_option autoImplicit false

variable {s : State} {ps : List (Producer s)}

def Sizes (ps : List (Producer s)) :=
  ps.map (fun p => p.log.length) = [9121,20190,12693,13680,7205]

theorem room (sizes : Sizes ps) :
    junctionLayout.count + 3 + ps.length < junctionLayout.first := by
  have n : ps.length = 5 := by simpa using congrArg List.length sizes
  rw [n]
  decide

theorem junction_history (h : Start junctionLayout s) (sizes : Sizes ps)
    (i : Inputs (ports junctionLayout s ps)) :
    ∃ (log : Log) (t : State), log.map Prod.fst = program junctionLayout ps joinFive ∧
      Trace s log t ∧ t.slot 206 = conclusion 186 ∧
      ∀ C : Carrier Claim, Cited Apply C s.frontier (history junctionLayout s)
        (events (fun j => min j junctionLayout.count) (history junctionLayout s).length log)
          t.frontier := by
  obtain ⟨q,e,out⟩ := junction i
  exact persistent h (room sizes) e out

theorem junction_sound {D : Type*} {base : Assignment D}
    (h : Start junctionLayout s) (sizes : Sizes ps)
    (i : Inputs (ports junctionLayout s ps)) (v : Valid s base) :
    Holds base (conclusion 186) := by
  obtain ⟨q,e,out⟩ := junction i
  exact sound h (room sizes) e out v (by rw [h.start]; unfold Bounded; decide +kernel)

theorem junction_size (sizes : Sizes ps) :
    (program junctionLayout ps joinFive).length = 62906 := by
  have n : ps.length = 5 := by simpa using congrArg List.length sizes
  unfold Sizes at sizes
  rw [instructions,sizes,n]
  decide +kernel

/-- Slot 6 begins in the shared snapshot. Slot 197 lies outside that
snapshot, even if a different producer published a result there.
Both can be read in the very step that overwrites them. -/
example :
    let op := Instruction.infer (.subst1 6 197 6 197) 6
    let again := Instruction.infer (.subst1 6 197 6 197) 197
    let w := next initialMarks op
    let u := next w again
    read junctionLayout initialMarks 6 = 6 ∧ read junctionLayout initialMarks 197 = 326 ∧
    read junctionLayout w 6 = 333 ∧ read junctionLayout w 197 = 326 ∧
    read junctionLayout u 6 = 333 ∧ read junctionLayout u 197 = 524 := by
  decide +kernel

theorem junction_compiled (h : Start junctionLayout s) (sizes : Sizes ps)
    (i : Inputs (ports junctionLayout s ps)) :
    ∃ (log : Log) (t : State),
      compiled junctionLayout (sources ps) joinFive = some (log.map Prod.fst) ∧
      Trace s log t ∧ t.slot 206 = conclusion 186 ∧
      ∀ C : Carrier Claim, Cited Apply C s.frontier (history junctionLayout s)
        (events (fun j => min j junctionLayout.count) (history junctionLayout s).length log)
          t.frontier := by
  obtain ⟨log,t,e,r,g,c⟩ := junction_history h sizes i
  exact ⟨log,t,by rw [compiled_eq _ _ _ h,e],r,g,c⟩

theorem junction_checked {parts : List Source}
    (h : Start junctionLayout s)
    (sizes : parts.map List.length = [9121,20190,12693,13680,7205])
    (i : Inputs (shared s))
    (ok : accepts s parts [70,115,141,168,182] = true) :
    ∃ (log : Log) (t : State),
      compiled junctionLayout parts joinFive = some (log.map Prod.fst) ∧
      log.length = 62906 ∧ Trace s log t ∧ t.slot 206 = conclusion 186 ∧
      (∀ C : Carrier Claim, Cited Apply C s.frontier (history junctionLayout s)
        (events (fun j => min j junctionLayout.count) (history junctionLayout s).length log)
          t.frontier) ∧
      (∀ {D : Type*} (base : Assignment D), Valid s base → Holds base (conclusion 186)) := by
  obtain ⟨ps,rfl,g⟩ := producers ok
  have n : Sizes ps := by simpa [sources,Sizes,Function.comp_def] using sizes
  rw [← shared_eq g] at i
  obtain ⟨log,t,e,r,w,c⟩ := junction_history h n i
  refine ⟨log,t,by rw [compiled_eq _ _ _ h,e],?_,r,w,c,fun {_} _ v => junction_sound h n i v⟩
  simpa using (congrArg List.length e).trans (junction_size n)

#print axioms junction_checked
#print axioms replayOps_eq
#print axioms junction_compiled
#print axioms junction_history
#print axioms junction_sound
#print axioms junction_size
#print axioms cited
#print axioms instructions

end FourColor.MicroLink
