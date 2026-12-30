import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryTest

/-!
# What remains after a real computation prefix
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}

def atState (M : Machine I Q) (x : Bits I) := run M x M.start

def seen (M : Machine I Q) (x : Bits I) := read M x M.start

def Wins (M : Machine I Q) : Test I := fun x => ∃ t, accept M (atState M x t)

def pin (M : Machine I Q) (x : Bits I) (t : ℕ) (y : Bits I) : Bits I :=
  fun i => if i ∈ seen M x t then x i else y i

def after (M : Machine I Q) (x : Bits I) (t : ℕ) : Test I :=
  fun y => Wins M (pin M x t y)

theorem initial (M : Machine I Q) (x : Bits I) : after M x 0 = Wins M := by
  funext y
  apply congrArg (Wins M)
  funext i
  simp [pin,seen,SkipProgram.read]

theorem same (M : Machine I Q) (x : Bits I) (t : ℕ) : after M x t x ↔ Wins M x := by
  unfold after
  rw [show pin M x t x = x by funext i; simp [pin]]

theorem replay (M : Machine I Q) (x : Bits I) (t : ℕ) (y : Bits I) :
    seen M (pin M x t y) t = seen M x t ∧
    atState M (pin M x t y) t = atState M x t :=
  trace_eq (fun _ hi => ite_eq_left hi)

theorem again (M : Machine I Q) (x : Bits I) (t : ℕ) (y : Bits I) :
    after M (pin M x t y) t = after M x t := by
  funext z
  apply congrArg (Wins M)
  funext i
  simp only [pin,(replay M x t y).1]
  split <;> rfl

theorem resume (M : Machine I Q) (x : Bits I) (t : ℕ) :
    Wins M x ↔ ∃ u, accept M (run M x (atState M x t) u) := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u,?_⟩
    unfold atState
    rw [← split_run]
    exact (padded hu (by omega : u ≤ t+u)).1
  · rintro ⟨u,hu⟩
    exact ⟨t+u,by unfold atState;rw [split_run];exact hu⟩

theorem advance (h : M.query (atState M x t) = some i) :
    seen M x (t+1) = seen M x t ∪ {i} := by
  unfold atState at h
  unfold seen
  rw [split_read]
  simp [SkipProgram.read,here,h]

theorem update_after (h : M.query (atState M x t) = some i) :
    after M x (t+1) = fixBit (after M x t) i (x i) := by
  funext y
  apply congrArg (Wins M)
  funext j
  by_cases e : j = i
  · subst j; simp [pin,advance h]
  · simp [pin,advance h,e]

theorem absent (h : Essential (after M x t) i) : i ∉ seen M x t := by
  intro hi
  obtain ⟨d,hd⟩ := h
  apply hd
  funext y
  apply congrArg (Wins M)
  funext j
  by_cases e : j = i
  · subst j; simp [pin,hi]
  · simp [pin,e]

theorem terminal (h : accept M (atState M x t)) : Flat (after M x t) := by
  intro _ y _
  exact ⟨t,by rwa [(replay M x t y).2]⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
