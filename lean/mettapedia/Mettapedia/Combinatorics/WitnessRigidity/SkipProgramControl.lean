import Mettapedia.Combinatorics.WitnessRigidity.SkipProgramTrace

/-!
# Using only the boundary nodes to check an entire run
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipProgram
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad
open scoped Classical

variable {I Q : Type*}

noncomputable section

variable {M : Machine I Q} {x y : Bits I} {s : Q} {t u b k : ℕ}
variable {σ : Fin (b+1) → Q} {G : I → I → Prop}

def boundaries (M : Machine I Q) (x : Bits I) (b k : ℕ) (j : Fin (b+1)) :=
  run M x M.start (j.val * k)

def segment (M : Machine I Q) (k : ℕ) (σ : Fin (b+1) → Q) (j : Fin b) : Block I where
  reads x := read M x (σ j.castSucc) k
  accepts x := σ 0 = M.start ∧ accept M (σ (Fin.last b)) ∧
    run M x (σ j.castSucc) k = σ j.succ
  fixed _ _ h := (trace_eq h).1
  pass _ _ h hp := ⟨hp.1,hp.2.1,(trace_eq h).2.trans hp.2.2⟩

theorem boundaries_pass (h : accept M (run M x M.start (b*k))) :
    Pass (segment M k (boundaries M x b k)) x := by
  intro j
  refine ⟨?_,?_,?_⟩
  · simp [boundaries,run]
  · simpa [boundaries] using h
  · simp [boundaries,Nat.succ_mul,split_run]

theorem agrees_boundaries (h : Pass (segment M k σ) x) (hb : 0 < b) :
    σ = boundaries M x b k := by
  funext j
  induction j using Fin.induction with
  | zero =>
    have hh := (h ⟨0,hb⟩).1
    simpa [boundaries,run] using hh
  | succ j ih =>
    have hh := (h j).2.2
    rw [ih] at hh
    simpa [boundaries,Nat.succ_mul,split_run] using hh.symm

def SoundRun (G : I → I → Prop) (M : Machine I Q) :=
  ∀ x t, accept M (run M x M.start t) → Legal G x

theorem segment_correct (hg : SoundRun G M) (hb : 0 < b) (σ : Fin (b+1) → Q) :
    Correct G (segment M k σ) := by
  intro x hx
  have he := (hx ⟨0,hb⟩).2.1
  rw [agrees_boundaries hx hb] at he
  exact hg x (b*k) he

theorem segment_small (M : Machine I Q) (x : Bits I) (σ : Fin (b+1) → Q) (i : Fin b) :
    ((segment M k σ i).reads x).card ≤ k :=
  (read_le _ _ _ _).trans (probes_le _ _ _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipProgram
