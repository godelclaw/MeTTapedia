import MettapediaFourColor.LocalPortMinorityCut

/-!
# Logical operations on columns of boundary readings
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Board

variable {r : ℕ}

def Lit (x : Row r) (s : ℕ) := s.testBit x.val = true

def one (r : ℕ) := fill (r+r)
def drop (r : ℕ) (s : ℕ) := one r ^^^ s

@[simp] theorem lit_zero (x : Row r) : ¬ Lit x 0 := by simp [Lit]
@[simp] theorem lit_one (x : Row r) : Lit x (one r) := by
  simp [Lit,one,fill_at,x.isLt]

@[simp] theorem lit_and (x : Row r) (s t : ℕ) :
    Lit x (s &&& t) ↔ Lit x s ∧ Lit x t := by simp [Lit,Nat.testBit_and]

@[simp] theorem lit_or (x : Row r) (s t : ℕ) :
    Lit x (s ||| t) ↔ Lit x s ∨ Lit x t := by simp [Lit,Nat.testBit_or]

@[simp] theorem lit_xor (x : Row r) (s t : ℕ) :
    Lit x (s ^^^ t) ↔ ¬ (Lit x s ↔ Lit x t) := by simp [Lit,Nat.testBit_xor]

@[simp] theorem lit_drop (x : Row r) (s : ℕ) :
    Lit x (drop r s) ↔ ¬ Lit x s := by simp [drop]

@[simp] theorem lit_pull (x : Row r) (a : Ink) (j : Pos r) (s : ℕ) :
    Lit x (pull a j s) ↔ Lit (cut a j x) s := by rw [Lit,pull_at]; rfl

def unions {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | u :: l => f u ||| unions f l

@[simp] theorem lit_unions {α : Type} (x : Row r) (f : α → ℕ) (l : List α) :
    Lit x (unions f l) ↔ ∃ u ∈ l, Lit x (f u) := by
  induction l with
  | nil => simp [unions]
  | cons u l ih => simp [unions,ih]

def someAt {n : ℕ} (f : Fin n → ℕ) := unions f (List.finRange n)
def every {n : ℕ} (r : ℕ) (f : Fin n → ℕ) := drop r (someAt fun i => drop r (f i))

@[simp] theorem lit_some {n : ℕ} (x : Row r) (f : Fin n → ℕ) :
    Lit x (someAt f) ↔ ∃ i, Lit x (f i) := by simp [someAt]

@[simp] theorem lit_every {n : ℕ} (x : Row r) (f : Fin n → ℕ) :
    Lit x (every r f) ↔ ∀ i, Lit x (f i) := by simp [every]

def left (i : Pos r) := if i.val = 0 then 0 else input (i.val-1) (r+r)
def right (i : Pos r) := if i.val = 0 then 0 else input (r+i.val-1) (r+r)

@[simp] theorem lit_left (x : Row r) (i : Pos r) :
    Lit x (left i) ↔ (row x i).1 = 1 := by
  cases i using Fin.cases with
  | zero => simp [left,origin]
  | succ i =>
    simp [left,after,Lit,entry,fstBit,input_at,x.isLt,bin]

@[simp] theorem lit_right (x : Row r) (i : Pos r) :
    Lit x (right i) ↔ (row x i).2 = 1 := by
  cases i using Fin.cases with
  | zero => simp [right,origin]
  | succ i =>
    simp [right,after,Lit,entry,sndBit,input_at,x.isLt,← Nat.add_assoc,bin]

def separate (i j : Pos r) := (left i ^^^ left j) ||| (right i ^^^ right j)

@[simp] theorem lit_separate (x : Row r) (i j : Pos r) :
    Lit x (separate i j) ↔ row x i ≠ row x j := by
  simp only [separate,lit_or,lit_xor,lit_left,lit_right]
  exact (show ∀ c d : Ink,
    (¬(c.1 = 1 ↔ d.1 = 1) ∨ ¬(c.2 = 1 ↔ d.2 = 1)) ↔ c ≠ d by decide +kernel) _ _

def ring (r : ℕ) := every r fun i : Pos r => separate i (i+1)

@[simp] theorem lit_ring (x : Row r) : Lit x (ring r) ↔ Proper (row x) := by
  simp only [ring,lit_every,lit_separate,Proper]

def layer (a : Ink) (i : Pos r) :=
  if a.1 = 0 then left i else if a.2 = 0 then right i else left i ^^^ right i

@[simp] theorem lit_layer (x : Row r) (a : Ink) (i : Pos r) (nz : a ≠ 0) :
    Lit x (layer a i) ↔ bit a (row x i) = 1 := by
  simp only [layer,apply_ite (Lit x),lit_left,lit_right,lit_xor]
  exact (show ∀ a c : Ink, a ≠ 0 → ((if a.1 = 0 then c.1 = 1
    else if a.2 = 0 then c.2 = 1 else ¬(c.1 = 1 ↔ c.2 = 1)) ↔ bit a c = 1)
    by decide +kernel) _ _ nz

end Board

end
end FourColor.Augment.Local.Port.Dual.Minority
