import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryLive
import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockSilent

/-!
# Every finite source history occurs on a consistent physical word
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead SkipProgram ProbeProjection Silent ResidualMemory
open scoped Classical

noncomputable section

variable {I J Q : Type*} {p : Wiring I J} {M : Machine J Q}
variable {q u : Q} {x : Bits I} {t : ℕ}

variable [Fintype Q]

theorem history (p : Wiring I J) (M : Machine J Q) (x : Bits I) (q : Q) (t : ℕ) :
    ∃ k, run M (p.bit x) q k = run (p.pull M) x q t ∧
      p.support (SkipProgram.read M (p.bit x) q k) = SkipProgram.read (p.pull M) x q t := by
  induction t generalizing q with
  | zero => exact ⟨0,rfl,by simp [SkipProgram.read,Wiring.support]⟩
  | succ t ih =>
    obtain ⟨a,ha,ha'⟩ := visible_step p M x q
    obtain ⟨b,hb,hb'⟩ := ih (SkipProgram.step (p.pull M) x q)
    refine ⟨a+b,?_,?_⟩
    · rw [split_run,ha,hb]
      exact (Function.iterate_succ_apply ..).symm
    rw [split_read,image_union,ha,ha',hb',SkipProgram.read]

theorem visits (p : Wiring I J) (M : Machine J Q) (x : Bits I) (t : ℕ) :
    ∃ k, atState M (p.bit x) k = atState (p.pull M) x t ∧
      p.support (seen M (p.bit x) k) = seen (p.pull M) x t :=
  history p M x M.start t

theorem accepted (p : Wiring I J) (M : Machine J Q) (x : Bits I) : Wins (p.pull M) x ↔ Wins M (p.bit x) := by
  constructor
  · rintro ⟨t,ht⟩
    exact Wiring.reflects (r := t) ⟨t,ht,Nat.le_add_left _ _⟩
  rintro ⟨t,ht⟩
  obtain ⟨path,hh,_⟩ := reached ht.1
  obtain ⟨_,hp,hq⟩ := Wiring.forward (p := p) hh
  refine ⟨(p.trace path).length,?_⟩
  erw [atState,hp.runs.1]
  exact ⟨hp.terminal,_,hq,ht.2⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
