import Mettapedia.Combinatorics.WitnessRigidity.ContingentExact

/-!
# Finite controllers for visible goals

Memory is counted after reading a report. A state issues one action.
After that, a new unfinished report updates memory. Success stops the
run immediately. The horizon only bounds the observation of a run.
The controller does not receive a clock.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent

structure Controller (M A C : Type*) where
  act : M → A
  next : M → C → M

variable {M A C I : Type*}

def Controller.unroll (K : Controller M A C) : (n : ℕ) → M → Plan A (Option C) Unit n
  | 0, _ => .finish ()
  | n+1, m => .move (K.act m) (fun
      | none => .finish ()
      | some c => K.unroll n (K.next m c))

namespace Countdown
open Finset
variable [LinearOrder I]

/-- Keep each possible unfinished successor in the specified cell. -/
noncomputable def advance (u s : Finset I) (a : I) := by
  classical
  exact u.filter fun y => ∃ x ∈ s, falls x a y

@[simp] theorem mem_advance {u s : Finset I} {a y : I} :
    y ∈ advance u s a ↔ y ∈ u ∧ ∃ x ∈ s, falls x a y := by
  classical
  simp [advance]

theorem advance_subset (u s : Finset I) (a : I) : advance u s a ⊆ u :=
  fun _ hy => (mem_advance.mp hy).1

@[simp] theorem advance_empty (u : Finset I) (a : I) : advance u ∅ a = ∅ := by
  ext
  simp

theorem outside {u s : Finset I} {a : I} (sub : s ⊆ u) (out : a ∉ u) :
    advance u s a = s := by
  ext y
  rw [mem_advance]
  constructor
  · rintro ⟨yu,x,hx,⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨rfl,_⟩⟩
    · exact hx
    · exact (out yu).elim
    · exact (out (sub hx)).elim
  · exact fun h => ⟨sub h,y,h,.inl ⟨fun e => out (e ▸ sub h),rfl⟩⟩

variable [Fintype I] [DecidableEq C]

def fibre (f : I → C) (c : C) := univ.filter (fun i => f i = c)

omit [LinearOrder I] in
@[simp] theorem in_fibre {f : I → C} {c : C} {i : I} :
    i ∈ fibre f c ↔ f i = c := by simp [fibre]

theorem advance_eq (f : I → C) (c : C) (s : Finset I) (a : I) :
    (game (reports f)).post (states s) a (some c) = states (advance (fibre f c) s a) := by
  ext y
  cases y with
  | none =>
    have no : none ∉ (game (reports f)).post (states s) a (some c) := by
      rintro ⟨_,⟨_,_,rfl⟩,h⟩
      exact h
    exact iff_of_false no (by simp [states])
  | some y => simp [reply,reports,and_comm]

def clears (f : I → C) (K : Controller M I C) (s : Finset I) (m : M) (n : ℕ) :=
  (game (reports f)).solves (states s) (K.unroll n m)

variable {f : I → C} {K : Controller M I C} {s : Finset I} {m : M} {n : ℕ}

omit [Fintype I] [DecidableEq C] in
theorem clears_zero : clears f K s m 0 ↔ s = ∅ := by
  constructor
  · intro h
    by_contra ne
    exact unfinished (nonempty_iff_ne_empty.mpr ne) (reports f) ⟨_,h⟩
  · rintro rfl
    simp [clears,System.solves,states]

theorem clears_succ : clears f K s m (n+1) ↔
    ∀ c, clears f K (advance (fibre f c) s (K.act m)) (K.next m c) n := by
  unfold clears
  rw [Controller.unroll,System.solves_move]
  constructor
  · intro h c
    simpa only [advance_eq] using h.2 (some c)
  · intro h
    refine ⟨fun x _ => enabled (r := reports f) (fun i => ⟨f i,rfl⟩) x _,?_⟩
    rintro (_|c)
    · rintro y ⟨_,⟨x,_,rfl⟩,step⟩
      rw [System.safe]
      exact step.2
    simpa only [advance_eq] using h c

end Countdown
end Mettapedia.Combinatorics.WitnessRigidity.Contingent
