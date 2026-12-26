import MettapediaFourColor.MicroHistory

/-!
# Restart at a shared snapshot and publish a single conclusion

The copy instruction uses the three reserved reflexive equations
for 0, 1 and 8. Its main argument is the slot of the last written
theorem. The public conclusion must have the form (8,f,0,1).
-/

namespace FourColor.MicroLink

open Mettapedia.Languages.Micromath
open InstructionSemantics PersistentReplay ModelExtension
open Mettapedia.GSLT.Compilation.Correctness.SetHistory

set_option autoImplicit false

def initialMarks : Marks := fun _ => false

def Bounded (n : Nat) (c : Claim) :=
  c.out ≤ n ∧ c.f ≤ n ∧ c.x ≤ n ∧ c.y ≤ n

structure Snapshot (L : Layout) (s t : State) : Prop where
  start : s.frontier = L.bound
  current : t.frontier = L.bound + L.offset
  shared : ∀ i, i < L.count → t.slot i = s.slot i
  bounded : ∀ i, i < L.count → Bounded L.bound (s.slot i)
  defaultSlot : ∀ i, L.count ≤ i → s.slot i = projectionFirst 0 0
  gap : t.slot (L.first-1) = projectionFirst 0 0
  truth : 8 ≤ L.bound
  copy0 : t.slot L.count = reflexivity 0
  copy1 : t.slot (L.count + 1) = reflexivity 1
  copy8 : t.slot (L.count + 2) = reflexivity 8
  room : L.count + 3 < L.first

variable {L : Layout} {s s' t u : State} {es : Log} {d dst f : Nat}

theorem unchanged {c : Claim} (b : Bounded L.bound c) : rename L c = c := by
  obtain ⟨i,j,k,l⟩ := b
  simp [rename,shift,i,j,k,l]

theorem restart (h : Snapshot L s t) : Mirrors L initialMarks s t := by
  refine ⟨h.start.ge,by rw [h.start,h.current],?_⟩
  intro i
  by_cases e : i < L.count
  · rw [unchanged (h.bounded i e)]
    simpa [read,initialMarks,e] using h.shared i e
  rw [h.defaultSlot _ (Nat.le_of_not_gt e)]
  simp [read,initialMarks,e,h.gap,rename,projectionFirst,shift_zero]

def copy (L : Layout) (d dst : Nat) : Instruction :=
  .infer (.subst1 (L.first+d) L.count (L.count+1) (L.count+2)) dst

def conclusion (f : Symbol) : Claim := ⟨8,f,0,1⟩

theorem copy_step (h : Snapshot L s t) (keep : Preserved L t u)
    (last : u.slot (L.first+d) = conclusion f) (dst : Nat) :
    step u (copy L d dst) = some {u with slot := Function.update u.slot dst (conclusion f)} := by
  have room := h.room
  simp only [copy,step,Inference.result,last,keep L.count (by omega),
    keep (L.count+1) (by omega),keep (L.count+2) (by omega),h.copy0,h.copy1,h.copy8]
  simp [substitute1?,Substitute1Guard,conclusion,reflexivity]

def Last (es : Log) (d : Nat) := ∃ before op e, es = before ++ [(op,e)] ∧ written op = some d

theorem last_written (last : Last es d) (w : Marks) : finalMarks w es d = true := by
  obtain ⟨before,op,e,rfl,r⟩ := last
  induction before generalizing w with
  | nil => simp [finalMarks,next,r]
  | cons h l ih => cases h; rw [List.cons_append,finalMarks]; apply ih

def moduleOps (L : Layout) (es : Log) (d dst : Nat) :=
  (rebase L initialMarks es).map Prod.fst ++ [copy L d dst]

theorem publish (h : Snapshot L s t) (run : Trace s es s') (last : Last es d)
    (out : s'.slot d = conclusion f) (dst : Nat) :
    ∃ v, (moduleOps L es d dst).foldlM step t = some v ∧
      v.frontier = s'.frontier + L.offset ∧ v.slot dst = conclusion (shift L f) ∧
      ∀ i, i < L.first → i ≠ dst → v.slot i = t.slot i := by
  obtain ⟨u,done,same,keep⟩ := link (restart h) run
  have copied : u.slot (L.first + d) = conclusion (shift L f) := by
    have e := same.slots d
    rw [out] at e
    rw [show read L (finalMarks initialMarks es) d = L.first + d by
      simp [read,last_written last]] at e
    rw [e]
    simp only [conclusion,rename,shift_zero,shift_one,show shift L 8 = 8 from ite_eq_left h.truth]
  refine ⟨{u with slot := Function.update u.slot dst (conclusion (shift L f))},
    ?_,same.frontier,Function.update_self _ _ _,?_⟩
  · simp [moduleOps,List.foldlM_append,trace_run done,copy_step h keep copied]
  intro i lt off
  simpa [off] using keep i lt

end FourColor.MicroLink
