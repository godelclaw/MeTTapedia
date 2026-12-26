import Mettapedia.Languages.Micromath.PersistentReplay

/-!
# Linking proof modules at the logical instruction level

Use the Micromath instruction semantics and the GSLT set-history
translation. Each module reads the same snapshot. The lower slots
hold the snapshot, the copies of the output claims and a blank
slot. The upper slots can hold arbitrary debris from earlier runs.
Names allocated above the starting frontier are shifted.

The correspondence concerns successful logical instructions on
natural indices. Parsing, allocation and machine word bounds are
separate implementation conditions.
-/

namespace FourColor.MicroLink

open Mettapedia.Languages.Micromath
open InstructionSemantics PersistentReplay ModelExtension
open Mettapedia.GSLT.Compilation.Correctness.SetHistory

set_option autoImplicit false

structure Layout where
  bound : Nat
  offset : Nat
  count : Nat
  first : Nat
  constants : 1 ≤ bound
  space : count < first

variable (L : Layout)

def shift (i : Nat) := if i ≤ L.bound then i else i + L.offset

def rename (c : Claim) : Claim :=
  ⟨shift L c.out,shift L c.f,shift L c.x,shift L c.y⟩

abbrev Marks := Nat → Bool

def read (w : Marks) (i : Nat) :=
  if w i then L.first + i else if i < L.count then i else L.first - 1

def next (w : Marks) (op : Instruction) : Marks :=
  match written op with
  | none => w
  | some d => Function.update w d true

def relocate (w : Marks) : Inference → Inference
  | .proj1 x y => .proj1 (shift L x) (shift L y)
  | .proj2 x y => .proj2 (shift L x) (shift L y)
  | .refl x => .refl (shift L x)
  | .subst1 i j k l => .subst1 (read L w i) (read L w j) (read L w k) (read L w l)
  | .subst2 i j k l => .subst2 (read L w i) (read L w j) (read L w k) (read L w l)

def emit (w : Marks) : Instruction → Instruction
  | .opaque => .opaque
  | .define f x y d => .define (shift L f) (shift L x) (shift L y) (L.first + d)
  | .infer a d => .infer (relocate L w a) (L.first + d)

theorem destination (op : Instruction) (w : Marks) :
    written (emit L w op) = (written op).map (L.first + ·) := by
  cases op <;> rfl

theorem shift_zero : shift L 0 = 0 := ite_eq_left (Nat.zero_le _)
theorem shift_one : shift L 1 = 1 := ite_eq_left L.constants

theorem shift_le {x n : Nat} (h : x ≤ n) : shift L x ≤ n + L.offset := by
  unfold shift
  split <;> omega

theorem shift_succ {n : Nat} (h : L.bound ≤ n) : shift L (n+1) = n + L.offset + 1 := by
  unfold shift
  split <;> omega

theorem mapped {op : Instruction} {n z : Nat} {cs : List Claim} {e : Option Claim}
    (w : Marks) (b : L.bound ≤ n) (h : Apply op n cs z e) :
    Apply (emit L w op) (n + L.offset) (cs.map (rename L)) (z + L.offset)
      (e.map (rename L)) := by
  cases h with
  | first => simp only [emit,relocate,List.map,Option.map,rename,shift_zero]; exact .first
  | second => simp only [emit,relocate,List.map,Option.map,rename,shift_one]; exact .second
  | refl => simp only [emit,relocate,List.map,Option.map,rename,shift_zero,shift_one]; exact .refl
  | sub1 => exact .sub1
  | sub2 => exact .sub2
  | allocate =>
    rw [Nat.add_right_comm]
    exact .allocate
  | define f x y =>
    simp only [emit,List.map,Option.map,rename,shift_succ L b]
    rw [show n + 1 + L.offset = n + L.offset + 1 by omega]
    exact .define (shift_le L f) (shift_le L x) (shift_le L y)

end FourColor.MicroLink
