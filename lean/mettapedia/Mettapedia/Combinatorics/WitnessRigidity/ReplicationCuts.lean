import Mettapedia.Combinatorics.WitnessRigidity.ReplicationExit

/-!
# Cutting an accepting path at arbitrary times
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Replication
open Finset CrossRead CrossMass SkipTrace SkipProgram
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {x y : Bits I} {s q : Q}
variable {t u v k b i j : ℕ}

structure First (M : Machine I Q) (x : Bits I) (t : ℕ) : Prop where
  terminal : accept M (run M x M.start t)
  before : ∀ u < t, ¬ accept M (run M x M.start u)

structure Cuts (g : ℕ → ℕ) (b t : ℕ) : Prop where
  zero : g 0 = 0
  mono : Monotone g
  last : g b = t

variable {g : ℕ → ℕ}

theorem first_le (ht : accept M (run M x M.start t)) : ∃ u ≤ t, First M x u := by
  have hh : ∃ v, accept M (run M x M.start v) := ⟨t,ht⟩
  exact ⟨Nat.find hh,Nat.find_min' hh ht,Nat.find_spec hh,fun _ => Nat.find_min hh⟩

theorem First.distinct (h : First M x t) (hu : u < v) (hv : v ≤ t) :
    run M x M.start u ≠ run M x M.start v := by
  intro he
  apply h.before (u+(t-v)) (by omega)
  rw [split_run,he,← split_run,Nat.add_sub_of_le hv]
  exact h.terminal

def marks (M : Machine I Q) (x : Bits I) (b : ℕ) (g : ℕ → ℕ) (j : Fin (b+1)) :=
  run M x M.start (g j.val)

variable [Fintype I]

def pieces (M : Machine I Q) (x : Bits I) (b : ℕ) (g : ℕ → ℕ) :=
  window M (marks M x b g)

theorem First.read_interval (ht : First M x t) (hg : Cuts g b t) (a : Fin b) :
    (pieces M x b g a).reads x =
      SkipProgram.read M x (run M x M.start (g a.val)) (g (a.val+1) - g a.val) := by
  have hu := hg.mono (Nat.le_succ a.val)
  have hv : g (a.val+1) ≤ t := (hg.mono a.isLt).trans_eq hg.last
  apply until_eq
  · simp only [marks,Fin.val_castSucc,Fin.val_succ,← split_run,Nat.add_sub_of_le hu]
  · intro j hj
    simp only [marks,Fin.val_castSucc,Fin.val_succ,← split_run]
    exact ht.distinct (by omega) hv

theorem First.pass (ht : First M x t) (hg : Cuts g b t) : Pass (pieces M x b g) x := by
  intro a
  refine ⟨?_,?_,g (a.val+1) - g a.val,?_⟩
  · simp [marks,run,hg.zero]
  · simpa only [marks,Fin.val_last,hg.last] using ht.terminal
  · simp only [marks,Fin.val_castSucc,Fin.val_succ,← split_run,
      Nat.add_sub_of_le (hg.mono (Nat.le_succ a.val))]

theorem First.prefix (ht : First M x t) (hg : Cuts g b t) (a : Fin b) :
    SkipProgram.read M x M.start (g (a.val+1)) =
      SkipProgram.read M x M.start (g a.val) ∪ (pieces M x b g a).reads x := by
  rw [ht.read_interval hg,← split_read,Nat.add_sub_of_le (hg.mono (Nat.le_succ a.val))]

end

end Mettapedia.Combinatorics.WitnessRigidity.Replication
