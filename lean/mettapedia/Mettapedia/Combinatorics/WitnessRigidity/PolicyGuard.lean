import Mettapedia.Combinatorics.WitnessRigidity.PolicyResidual

/-!
# An enabled action that cannot occur in a successful plan

The initial state has one correct immediate answer. The left machine
additionally offers a move into a dead end with no correct answer.
The right machine disables it. All successful plans agree at every
horizon. Adding an unconditional exit makes the difference observable.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Policy.Guard

def machine (on : Bool) : System Bool Unit Unit Unit where
  accept x _ := x = true
  step x _ _ y := on = true ∧ x = true ∧ y = false

theorem stuck {n : ℕ} (p : Plan Unit Unit Unit n) (on : Bool) :
    ¬ (machine on).safe p false := by
  cases p with
  | finish => simp [System.safe,machine]
  | move => simp [System.safe,System.enabled,machine]

theorem same (on off : Bool) (n : ℕ) :
    transfer (machine on) {true} (machine off) {true} n := by
  intro p h
  cases p with
  | finish => exact h
  | move a c =>
    have root := h true rfl
    rw [System.safe] at root
    obtain ⟨o,y,hy⟩ := root.1
    have e : y = false := hy.2.2
    subst y
    exact (stuck (c o) on (root.2 _ _ hy)).elim

theorem distinguish (n : ℕ) :
    ¬ refines (machine true) {true} (machine false) {true} (n+1) := by
  intro sim
  have ready := (sim [] (Nat.zero_le _) trivial).2 (Nat.zero_lt_succ n) ()
  simp [System.ready,System.enabled,System.after,machine] at ready

def extended (on : Bool) : System Bool Unit Unit (Option Unit) where
  accept x w := w = none ∨ x = true
  step := (machine on).step

theorem new_test (n : ℕ) :
    ¬ transfer (extended true) {true} (extended false) {true} (n+1) := by
  intro sim
  have result := sim (.move () (fun _ => .finish none))
  simp [System.solves,System.safe,System.enabled,extended,machine] at result

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Policy.Guard
