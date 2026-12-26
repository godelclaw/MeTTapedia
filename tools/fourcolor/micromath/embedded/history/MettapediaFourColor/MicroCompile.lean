import Std.Data.HashSet
import MettapediaFourColor.MicroJunction

/-!
# Linking from instructions alone

The executable input forgets the recorded output of each instruction,
the final frontier and the address of the exported claim. Recover the
last two from the operations and show that the program is unchanged.
-/

namespace FourColor.MicroLink

open Mettapedia.Languages.Micromath
open InstructionSemantics PersistentReplay ModelExtension
open Mettapedia.GSLT.Compilation.Correctness.SetHistory

set_option autoImplicit false


def alloc : Instruction → Nat
  | .opaque | .define .. => 1
  | .infer .. => 0

def stepMarks (L : Layout) (a : Std.HashSet Nat × List Instruction) (op : Instruction) :=
  let ids := match written op with
    | none => a.1
    | some d => a.1.insert d
  (ids,emit L a.1.contains op :: a.2)

theorem marks_next (set : Std.HashSet Nat) (op : Instruction) :
    (match written op with | none => set | some d => set.insert d).contains =
      next set.contains op := by
  funext i
  unfold next
  cases written op with
  | none => rfl
  | some d =>
    by_cases h : i = d
    · subst i; simp
    simp [Std.HashSet.contains_insert,h,Ne.symm h]

def translate (L : Layout) (ops : List Instruction) : List Instruction :=
  (ops.foldl (stepMarks L) (∅,[])).2.reverse

theorem translate_aux (L : Layout) (w : Std.HashSet Nat) (es : Log) (acc : List Instruction) :
    ((es.map Prod.fst).foldl (stepMarks L) (w,acc)).2.reverse =
    acc.reverse ++ (rebase L w.contains es).map Prod.fst := by
  induction es generalizing w acc with
  | nil => simp [rebase]
  | cons h es ih =>
    cases h
    simp only [List.map_cons,List.foldl_cons,stepMarks,ih]
    simp [rebase,marks_next]

theorem translate_eq (L : Layout) (es : Log) :
    translate L (es.map Prod.fst) = (rebase L initialMarks es).map Prod.fst := by
  have empty : (∅ : Std.HashSet Nat).contains = initialMarks := by
    funext; simp [initialMarks]
  simp [translate,translate_aux,empty]

theorem allocation {s t : State} {es : Log} (h : Trace s es t) :
    t.frontier = s.frontier + ((es.map Prod.fst).map alloc).sum := by
  induction h with
  | stop => simp
  | @next s op t es u first _ ih =>
    have H : t.frontier = s.frontier + alloc op := by
      cases op <;> simp [step,alloc] at first ⊢
      · obtain ⟨_,_,rfl⟩ := first; rfl
      · cases first; rfl
      · obtain ⟨_,rfl⟩ := first; rfl
    simp [ih,H,Nat.add_assoc]

abbrev Source := List Instruction

def assemble (L : Layout) (dst : Nat) : List Source → Option (List Instruction)
  | [] => some []
  | ops :: ps => do
    let d ← ops.getLast? >>= written
    let rest ← assemble {L with offset := L.offset + (ops.map alloc).sum} (dst+1) ps
    return translate L ops ++ [copy L d dst] ++ rest

variable {s : State}

def sources (ps : List (Producer s)) := ps.map fun p => p.log.map Prod.fst

theorem assemble_eq (L : Layout) (dst : Nat) (ps : List (Producer s))
    (h : s.frontier = L.bound) :
    assemble L dst (sources ps) = some (stream L dst ps) := by
  induction ps generalizing L dst with
  | nil => rfl
  | cons p ps ih =>
    have eq : bump L p = {L with offset := L.offset + ((p.log.map Prod.fst).map alloc).sum} := by
      simp only [bump,allocation p.run,h]
      congr 1
      omega
    have last : ((p.log.map Prod.fst).getLast? >>= written) = some p.slot := by
      obtain ⟨before,op,e,a,b⟩ := p.last
      simp [a,b]
    change assemble L dst (p.log.map Prod.fst :: sources ps) = _
    rw [assemble,last,stream,eq]
    rw [ih {L with offset := L.offset + ((p.log.map Prod.fst).map alloc).sum} _ h]
    simp [translate_eq,moduleOps]

def compiled (L : Layout) (parts : List Source) (tail : List Instruction) :
    Option (List Instruction) := do
  let ops ← assemble L (L.count + 3) parts
  return header L.count ++ ops ++ tail

theorem compiled_eq (L : Layout) (ps : List (Producer s)) (tail : List Instruction)
    (h : Start L s) :
    compiled L (sources ps) tail = some (program L ps tail) := by
  simp [compiled,assemble_eq L _ ps h.start,program]

end FourColor.MicroLink
