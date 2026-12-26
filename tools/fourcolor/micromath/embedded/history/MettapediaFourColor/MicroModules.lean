import MettapediaFourColor.MicroPublish

/-!
# Reuse one workspace for any number of proof modules

An export names a snapshot symbol, so its public claim is
independent of how many local names were allocated before it.
Private names advance the frontier even when the next module
immediately overwrites the same theorem slots.
-/

namespace FourColor.MicroLink

open Mettapedia.Languages.Micromath
open InstructionSemantics PersistentReplay ModelExtension
open Mettapedia.GSLT.Compilation.Correctness.SetHistory

set_option autoImplicit false

structure Producer (s : State) where
  log : Log
  final : State
  slot : Nat
  goal : Nat
  run : Trace s log final
  last : Last log slot
  out : final.slot slot = conclusion goal
  known : goal ≤ s.frontier

variable {L : Layout} {s t : State}

def bump (L : Layout) (p : Producer s) : Layout :=
  {L with offset := p.final.frontier + L.offset - L.bound}

def stream (L : Layout) (dst : Nat) : List (Producer s) → List Instruction
  | [] => []
  | p :: ps => moduleOps L p.log p.slot dst ++ stream (bump L p) (dst+1) ps

def Delivered (t : State) (dst : Nat) : List (Producer s) → Prop
  | [] => True
  | p :: ps => t.slot dst = conclusion p.goal ∧ Delivered t (dst+1) ps

theorem size (L : Layout) (dst : Nat) (ps : List (Producer s)) :
    (stream L dst ps).length = (ps.map (fun p => p.log.length)).sum + ps.length := by
  induction ps generalizing L dst with
  | nil => simp [stream]
  | cons p ps ih =>
    rw [stream,List.length_append,ih]
    simp only [moduleOps,List.length_append,List.length_map,length,List.length_cons,
      List.length_nil,List.map_cons,List.sum_cons]
    omega

theorem frontier_le {es : Log} (r : Trace s es t) : s.frontier ≤ t.frontier := by
  induction r with
  | stop => exact Nat.le_refl _
  | next e _ ih => exact (increases (instruction_iff.mpr ⟨_,e,rfl,rfl⟩)).trans ih

theorem continue_at (h : Snapshot L s t) (p : Producer s) {d : Nat} (lo : L.count + 3 ≤ d)
    (hi : d + 1 < L.first) :
    ∃ u, (moduleOps L p.log p.slot d).foldlM step t = some u ∧
      Snapshot (bump L p) s u ∧ u.slot d = conclusion p.goal ∧
        ∀ i, i < d → u.slot i = t.slot i := by
  obtain ⟨u,run,top,out,keep⟩ := publish h p.run p.last p.out d
  have known : p.goal ≤ L.bound := p.known.trans h.start.le
  rw [shift,ite_eq_left known] at out
  have more : L.bound ≤ p.final.frontier := h.start.ge.trans (frontier_le p.run)
  refine ⟨u,run,?_,out,fun i lt => keep i (by omega) (by omega)⟩
  have same (i) (lt : i < d) := keep i (by omega) (by omega)
  refine ⟨h.start,?_,fun i lt => (same i (by have a : i < L.count := lt; omega)).trans (h.shared i lt),
    h.bounded,h.defaultSlot,(keep (L.first-1) (by omega) (by omega)).trans h.gap,h.truth,
    (same L.count (by omega)).trans h.copy0,(same (L.count+1) (by omega)).trans h.copy1,
    (same (L.count+2) (by omega)).trans h.copy8,h.room⟩
  simp only [bump]
  omega

theorem modules (h : Snapshot L s t) (ps : List (Producer s)) {d : Nat} (lo : L.count + 3 ≤ d)
    (hi : d + ps.length < L.first) :
    ∃ u, (stream L d ps).foldlM step t = some u ∧ Delivered u d ps ∧
      ∀ i, i < d → u.slot i = t.slot i := by
  induction ps generalizing L t d with
  | nil => exact ⟨t,rfl,trivial,fun _ _ => rfl⟩
  | cons p ps ih =>
    rw [List.length_cons] at hi
    obtain ⟨u,b,nextSnap,new,keep⟩ := continue_at h p lo (by omega)
    obtain ⟨v,e,got,k⟩ := ih nextSnap (d := d+1) (by simp only [bump]; omega)
      (by simp only [bump]; omega)
    refine ⟨v,?_,⟨(k d (by omega)).trans new,got⟩,fun i q => (k i (by omega)).trans (keep i q)⟩
    simp [stream,List.foldlM_append,b,e]

end FourColor.MicroLink
