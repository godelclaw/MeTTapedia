import Mettapedia.Combinatorics.WitnessRigidity.SkipLoadSurplus

/-!
# A deterministic branching program with stationary terminals and possible loops
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipProgram
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad
open scoped Classical

variable {I Q : Type*}

noncomputable section

structure Machine (I Q : Type*) where
  query : Q → Option I
  next : Q → Bool → Q
  start : Q
  final : Q → Prop

variable {M : Machine I Q} {x y : Bits I} {s : Q} {t u b k : ℕ}

def step (M : Machine I Q) (x : Bits I) (s : Q) :=
  match M.query s with
  | none => s
  | some i => M.next s (x i)

def accept (M : Machine I Q) (s : Q) := M.query s = none ∧ M.final s

def run (M : Machine I Q) (x : Bits I) (s : Q) (t : ℕ) := (step M x)^[t] s

def here (M : Machine I Q) (s : Q) : Finset I :=
  match M.query s with
  | none => ∅
  | some i => {i}

def read (M : Machine I Q) (x : Bits I) (s : Q) : ℕ → Finset I
  | 0 => ∅
  | n+1 => here M s ∪ read M x (step M x s) n

def probes (M : Machine I Q) (x : Bits I) (s : Q) : ℕ → ℕ
  | 0 => 0
  | n+1 => (here M s).card + probes M x (step M x s) n

theorem read_le (M : Machine I Q) (x : Bits I) (s : Q) (n : ℕ) :
    (read M x s n).card ≤ probes M x s n := by
  induction n generalizing s with
  | zero => simp [read,probes]
  | succ n ih =>
    rw [read,probes]
    exact (card_union_le _ _).trans (Nat.add_le_add_left (ih _) _)

theorem probes_le (M : Machine I Q) (x : Bits I) (s : Q) (n : ℕ) :
    probes M x s n ≤ n := by
  induction n generalizing s with
  | zero => simp [probes]
  | succ n ih =>
    have hh : (here M s).card ≤ 1 := by unfold here;split <;> simp
    rw [probes]
    exact (Nat.add_le_add hh (ih _)).trans_eq (Nat.add_comm _ _)

theorem split_run (M : Machine I Q) (x : Bits I) (s : Q) (t u : ℕ) :
    run M x s (t + u) = run M x (run M x s t) u := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply _ _ _ _

theorem split_read (M : Machine I Q) (x : Bits I) (s : Q) (t u : ℕ) :
    read M x s (t + u) = read M x s t ∪ read M x (run M x s t) u := by
  induction t generalizing s with
  | zero => simp [read,run]
  | succ t ih =>
    rw [Nat.succ_add,read,ih,read,union_assoc]
    simp only [run,Function.iterate_succ_apply]

theorem split_probes (M : Machine I Q) (x : Bits I) (s : Q) (t u : ℕ) :
    probes M x s (t + u) = probes M x s t + probes M x (run M x s t) u := by
  induction t generalizing s with
  | zero => simp [probes,run]
  | succ t ih =>
    rw [Nat.succ_add,probes,ih,probes,Nat.add_assoc]
    simp only [run,Function.iterate_succ_apply]

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipProgram
