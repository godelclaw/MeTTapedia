module

public import Mettapedia.Machines.IterBehavior

/-!
# Resuming a retained Iter batch after a revision

The input wire here is the sequence of retained call names, projected
to the bit "is nop". An observation is the entire finish answer at a
chosen clock flag. A suspended continuation fixes how the two bits are
used at the end. The receiving rules still determine how to tally each
name and how to interpret the resulting instruction.

For any pair of deterministic two-state tables it suffices to compare
all continuations of length at most two. This tests future behavior
from a particular pair of states. It permits a change of representation.
It does not certify external effects, provider fairness or a program
with more hidden states.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.IterController.Revision

/-- A terminal observation can include the entire save decision. -/
structure Table (Output : Type) where
  tally : Bool → Bool → Bool
  finish : Bool → Output

variable {Output : Type}

def run (m : Table Output) (state : Bool) (remaining : List Bool) : Output :=
  m.finish (remaining.foldl m.tally state)

@[simp] theorem run_nil (m : Table Output) (s : Bool) :
    run m s [] = m.finish s := rfl

@[simp] theorem run_cons (m : Table Output) (s x : Bool) (tail : List Bool) :
    run m s (x :: tail) = run m (m.tally s x) tail := rfl

def Compatible (m n : Table Output) (s t : Bool) : Prop :=
  ∀ remaining, run m s remaining = run n t remaining

/-- The same future input must be accepted on both sides. -/
def Preserves (m n : Table Output) (rel : Bool → Bool → Prop) : Prop :=
  ∀ s t, rel s t → m.finish s = n.finish t ∧
    ∀ x, rel (m.tally s x) (n.tally t x)

theorem compatible_iff (m n : Table Output) (s t : Bool) :
    Compatible m n s t ↔ ∃ rel, rel s t ∧ Preserves m n rel := by
  constructor
  · intro h
    exact ⟨Compatible m n, h, fun _ _ e => ⟨e [], fun x xs => e (x :: xs)⟩⟩
  · rintro ⟨rel, h, keep⟩ remaining
    induction remaining generalizing s t with
    | nil => exact (keep s t h).1
    | cons x xs ih => exact ih _ _ ((keep s t h).2 x)

def probes : List (List Bool) :=
  [[], [false], [true], [false,false], [false,true], [true,false], [true,true]]

/-- Once a transition reaches the other output, both configurations
are accounted for. -/
private theorem two_states {s t : Bool} (h : s ≠ t) (u : Bool) : u = s ∨ u = t := by
  cases s <;> cases t <;> cases u <;> simp_all

private theorem constant_from (m : Table Output) (s : Bool)
    (flat : ∀ i, m.finish (m.tally s i) = m.finish s) (xs : List Bool) :
    run m s xs = m.finish s := by
  by_cases fixed : ∀ i, m.tally s i = s
  · induction xs with
    | nil => rfl
    | cons x t ih => simpa only [run_cons, fixed] using ih
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp fixed
    unfold run
    rcases two_states hi (xs.foldl m.tally s) with e | e
    · rw [e, flat]
    · rw [e]

/-- Two steps are enough, even if an edit changes both tally and finish. -/
theorem probes_iff (m n : Table Output) (s t : Bool) :
    (∀ xs ∈ probes, run m s xs = run n t xs) ↔ Compatible m n s t := by
  refine ⟨fun tests => ?_, fun h xs _ => h xs⟩
  have empty : m.finish s = n.finish t := tests [] (by simp [probes])
  have one (i) : m.finish (m.tally s i) = n.finish (n.tally t i) :=
    tests [i] (by cases i <;> simp [probes])
  have two (i j) : m.finish (m.tally (m.tally s i) j) = n.finish (n.tally (n.tally t i) j) :=
    tests [i,j] (by cases i <;> cases j <;> simp [probes])
  by_cases flat : ∀ i, m.finish (m.tally s i) = m.finish s
  · have flat' (i) : n.finish (n.tally t i) = n.finish t := by rw [← one, flat, empty]
    intro xs
    rw [constant_from m s flat, constant_from n t flat', empty]
  · obtain ⟨i, change⟩ := Classical.not_forall.mp flat
    have left : m.tally s i ≠ s := fun e => change (congrArg m.finish e)
    have right : n.tally t i ≠ t :=
      fun e => change ((one i).trans ((congrArg n.finish e).trans empty.symm))
    apply (compatible_iff m n s t).mpr
    refine ⟨fun a b => m.finish a = n.finish b, empty, ?_⟩
    intro a b eq
    refine ⟨eq, fun x => ?_⟩
    rcases two_states left a with rfl | rfl <;> rcases two_states right b with rfl | rfl
    · exact two i x
    · exact False.elim (change (eq.trans empty.symm))
    · exact False.elim (change ((one i).trans eq.symm))
    · exact one x

/-- Return a distinguishing suffix, checking shorter suffixes first. -/
def difference [DecidableEq Output] (m n : Table Output) (s t : Bool) : Option (List Bool) :=
  probes.find? (fun xs => decide (run m s xs ≠ run n t xs))

theorem difference_none [DecidableEq Output] (m n : Table Output) (s t : Bool) :
    difference m n s t = none ↔ Compatible m n s t := by
  rw [← probes_iff, difference, List.find?_eq_none]
  simp

theorem difference_some [DecidableEq Output] {m n : Table Output} {s t : Bool} {xs : List Bool}
    (hit : difference m n s t = some xs) :
    xs.length ≤ 2 ∧ run m s xs ≠ run n t xs := by
  unfold difference at hit
  have found := List.mem_of_find?_eq_some hit
  have ne := List.find?_some hit
  refine ⟨?_, by simpa using ne⟩
  simp only [probes, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- No shorter suffix can distinguish the same starting states. -/
theorem difference_shortest [DecidableEq Output] {m n : Table Output} {s t : Bool}
    {xs : List Bool} (hit : difference m n s t = some xs)
    (ys : List Bool) (short : ys.length < xs.length) :
    run m s ys = run n t ys := by
  have bound := (difference_some hit).1
  have listed : ys ∈ probes := by
    match ys with
    | [] => simp [probes]
    | [b] => cases b <;> simp [probes]
    | _ :: _ :: _ => simp at short; omega
  have ordered : probes.Pairwise (fun a b => a.length ≤ b.length) := by decide
  unfold difference at hit
  obtain ⟨_, pre, post, eq, pass⟩ := List.find?_eq_some_iff_append.mp hit
  rw [eq, List.pairwise_append] at ordered
  rw [eq, List.mem_append, List.mem_cons] at listed
  rcases listed with early | rfl | late
  · simpa using pass ys early
  · exact False.elim (Nat.lt_irrefl _ short)
  · exact False.elim (Nat.not_le_of_lt short ((List.pairwise_cons.mp ordered.2.1).1 _ late))

/-- Use a different table for each clock observation. A saved
continuation can reorder the arguments of the receiver's Finish rule. -/
def upstream (full : Bool) : Table Answer where
  tally seen named := seen || named
  finish seen := .boundary (seen || full) seen (seen || full)

def names (calls : List Upstream.Call) : List Bool :=
  calls.map (fun call => call.name == "nop")

theorem tally_retained (full prior : Bool) (cap : Nat) (calls : List Upstream.Call) :
    (names (calls.take cap)).foldl (upstream full).tally prior =
      (prior || Upstream.calledNop cap calls) := by
  unfold names
  rw [List.foldl_map]
  exact Upstream.tally_names (calls.take cap) prior

/-- The receiving table gives the same answer and leaves the same
layers as the original finish instruction, for every retained suffix. -/
theorem finish_after_revision (m : Table Answer) (full prior imported : Bool)
    (compatible : Compatible (upstream full) m prior imported)
    (cap : Nat) (calls : List Upstream.Call) (layers : Layers) :
    step (.finish (prior || Upstream.calledNop cap calls) full) layers =
      some (run m imported (names (calls.take cap)), layers) := by
  rw [← compatible, run, tally_retained]
  rfl

/-- Holding one input fixed is weaker than keeping every possible input open.
The edited table retains only the last name. -/
def lastOnly (full : Bool) : Table Answer :=
  { upstream full with tally := fun _ named => named }

theorem two_needed (full : Bool) :
    (∀ xs : List Bool, xs.length ≤ 1 →
      run (upstream full) false xs = run (lastOnly full) false xs) ∧
    difference (upstream full) (lastOnly full) false false = some [true, false] := by
  constructor
  · intro xs short
    match xs with
    | [] => rfl
    | [_] => simp [run, upstream, lastOnly]
    | _ :: _ :: _ => simp at short
  · cases full <;> decide

/-- Changing the behavior of a clock-only pause matters only when
the batch can finish without a retained nop. -/
def selectOnLimit (full : Bool) : Table Answer :=
  { upstream full with
    finish := fun seen => .boundary (seen || full) (seen || full) (seen || full) }

theorem limit_change (full seen : Bool) :
    Compatible (upstream full) (selectOnLimit full) seen seen ↔
      (full = false ∨ seen = true) := by
  rw [← difference_none]
  cases full <;> cases seen <;> decide

/-! ## Fixed pending lists

The bit summarizes the consumed prefix at the finish boundary. If the
rest has already been chosen and the observer sees each invocation,
even lists of ordinary calls require arbitrarily many distinct states.
Here the empty list is ready to save and every other list drops one head.
-/

structure PendingView (S : Type) where
  encode : List Bool → S
  next : S → S → Prop
  done : ∀ t, ¬ next (encode []) t

variable {S : Type}

/-- Require only the behavior of lists that can actually fit the cap.
An observer sees steps, even if it cannot tell the call names apart. -/
def PendingView.exact (v : PendingView S) (cap : Nat) : Prop :=
  ∀ name tail, tail.length < cap →
    ∀ t, v.next (v.encode (name :: tail)) t ↔ t = v.encode tail

theorem length_visible (v : PendingView S) {cap : Nat} (valid : v.exact cap)
    (xs ys : List Bool) (hx : xs.length ≤ cap) (hy : ys.length ≤ cap)
    (same : v.encode xs = v.encode ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have step := (valid y ys hy _).mpr rfl
      exact False.elim (v.done _ (same.symm ▸ step))
  | cons x xs ih =>
    have step : v.next (v.encode (x :: xs)) (v.encode xs) := (valid x xs hx _).mpr rfl
    rw [same] at step
    cases ys with
    | nil => exact False.elim (v.done _ step)
    | cons y ys =>
      exact congrArg Nat.succ (ih ys (Nat.le_of_succ_le hx) (Nat.le_of_succ_le hy)
        ((valid y ys hy _).mp step))

/-- A cap of ten, for instance, requires at least eleven images just
to distinguish pending lengths, even with a single call name. -/
theorem capped_lengths (v : PendingView S) (cap : Nat) (valid : v.exact cap) :
    Function.Injective (fun n : Fin (cap+1) => v.encode (List.replicate n.val false)) := by
  intro i j h
  have eq := length_visible v valid (List.replicate i.val false)
    (List.replicate j.val false) (by simp [Nat.le_of_lt_succ i.isLt])
    (by simp [Nat.le_of_lt_succ j.isLt]) h
  exact Fin.ext (by simpa using eq)

theorem distinct_lengths (v : PendingView S) (valid : ∀ cap, v.exact cap) :
    Function.Injective (fun n => v.encode (List.replicate n false)) := by
  intro i j h
  simpa using length_visible v (valid (max i j))
    (List.replicate i false) (List.replicate j false) (by simpa using Nat.le_max_left i j)
    (by simpa using Nat.le_max_right i j) h

/-- Keeping the length is enough for this restricted observation.
The exact call sequence would require more information. -/
def countdown : PendingView Nat where
  encode := List.length
  next a b := a = b + 1
  done := by simp

theorem countdown_exact (cap : Nat) : countdown.exact cap := by
  intro name tail _ t
  simp [countdown, eq_comm]

end Mettapedia.Machines.IterController.Revision
