import MettapediaFourColor.MicroModules

/-!
# Shared prologue, publication and consumer

A final consumer uses the original snapshot and the published
claims. It suffices to establish its behaviour on those inputs,
irrespective of overwritten scratch slots or extra private names.
-/

namespace FourColor.MicroLink

open Mettapedia.Languages.Micromath
open InstructionSemantics PersistentReplay ModelExtension
open Mettapedia.GSLT.Compilation.Correctness.SetHistory

set_option autoImplicit false

def header (count : Nat) : List Instruction :=
  [.infer (.refl 0) count,.infer (.refl 1) (count+1),.infer (.refl 8) (count+2)]

def program (L : Layout) {s : State} (ps : List (Producer s)) (tail : List Instruction) :=
  header L.count ++ stream L (L.count + 3) ps ++ tail

variable {L : Layout} {s : State}

structure Start (L : Layout) (s : State) : Prop where
  start : s.frontier = L.bound
  offset : L.offset = 0
  bounded : ∀ i, i < L.count → Bounded L.bound (s.slot i)
  defaultSlot : ∀ i, L.count ≤ i → s.slot i = projectionFirst 0 0
  truth : 8 ≤ L.bound
  room : L.count + 3 < L.first

theorem setup (h : Start L s) :
    ∃ t, (header L.count).foldlM step s = some t ∧ Snapshot L s t := by
  let slot := Function.update (Function.update
    (Function.update s.slot L.count (reflexivity 0)) (L.count+1) (reflexivity 1))
    (L.count+2) (reflexivity 8)
  have room := h.room
  refine ⟨⟨s.frontier,slot⟩,rfl,h.start,by simp [h.offset,h.start],?_,h.bounded,
    h.defaultSlot,?_,h.truth,?_,?_,?_,room⟩
  · intro i e
    have a : i < L.count := e
    simp [slot,show i ≠ L.count by omega,
      show i ≠ L.count+1 by omega,show i ≠ L.count+2 by omega]
  · change slot (L.first-1) = _
    simp [slot,show L.first-1 ≠ L.count by omega,
      show L.first-1 ≠ L.count+1 by omega,show L.first-1 ≠ L.count+2 by omega,
      h.defaultSlot (L.first-1) (by omega)]
  all_goals simp [slot]

theorem instructions (L : Layout) (ps : List (Producer s)) (tail : List Instruction) :
    (program L ps tail).length = 3 + (ps.map (fun p => p.log.length)).sum +
      ps.length + tail.length := by
  simp only [program,List.length_append,size]
  rw [show (header L.count).length = 3 from rfl]
  omega

def Consumer (L : Layout) (s : State) (ps : List (Producer s))
    (tail : List Instruction) (dst : Nat) (goal : Claim) :=
  ∀ t : State, (∀ i, i < L.count → t.slot i = s.slot i) →
    Delivered t (L.count + 3) ps →
    ∃ u, tail.foldlM step t = some u ∧ u.slot dst = goal

theorem compose (h : Start L s) {ps : List (Producer s)}
    (fit : L.count + 3 + ps.length < L.first)
    {tail : List Instruction} {dst : Nat} {goal : Claim}
    (join : Consumer L s ps tail dst goal) :
    ∃ u, (program L ps tail).foldlM step s = some u ∧ u.slot dst = goal := by
  obtain ⟨t,a,snap⟩ := setup h
  obtain ⟨m,e,all,keep⟩ := modules snap ps (Nat.le_refl _) fit
  obtain ⟨u,last,res⟩ := join m (fun i lt => (keep i (by omega)).trans (snap.shared i lt)) all
  exact ⟨u,by simp [program,List.foldlM_append,a,e,last],res⟩

end FourColor.MicroLink
