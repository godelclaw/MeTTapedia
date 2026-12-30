import Mettapedia.Combinatorics.WitnessRigidity.ProbeRestore

/-!
# Tracking a single source query through a chain of fixed queries
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead SkipProgram ProbeProjection Silent
open scoped Classical

noncomputable section

variable {I J Q : Type*} {p : Wiring I J} {M : Machine J Q}
variable {q u : Q} {x : Bits I} {t : ℕ}

theorem image_union (p : Wiring I J) (U V : Finset J) :
    p.support (U ∪ V) = p.support U ∪ p.support V := by
  ext i
  simp only [Wiring.mem_support,mem_union]
  grind

theorem skip (h : Exit (p.advance M) q t u) (x : Bits I) :
    run M (p.bit x) q t = u ∧ p.support (SkipProgram.read M (p.bit x) q t) = ∅ := by
  induction h with
  | stop => simp [run,SkipProgram.read,Wiring.support]
  | @step a b c n ha _ ih =>
    cases he : M.query a with
    | none => simp [Wiring.advance,he] at ha
    | some j =>
      cases hj : p.tap j with
      | some i => simp [Wiring.advance,he,hj] at ha
      | none =>
        have hs : SkipProgram.step M (p.bit x) a = b := by
          simpa [SkipProgram.step,Wiring.bit,Wiring.advance,he,hj] using ha
        have hh : p.support (here M a) = ∅ := by
          ext i
          simp [Wiring.mem_support,here,he,hj]
        rw [show run M (p.bit x) a (n+1) =
            run M (p.bit x) (SkipProgram.step M (p.bit x) a) n from Function.iterate_succ_apply ..,
          SkipProgram.read,image_union,hh,empty_union,hs]
        exact ih

variable [Fintype Q]

theorem visible_step (p : Wiring I J) (M : Machine J Q) (x : Bits I) (q : Q) :
    ∃ t, run M (p.bit x) q t = SkipProgram.step (p.pull M) x q ∧
      p.support (SkipProgram.read M (p.bit x) q t) = here (p.pull M) q := by
  cases h : (p.pull M).query q with
  | none => exact ⟨0,by simp [run,SkipProgram.step,h],by simp [SkipProgram.read,here,h,Wiring.support]⟩
  | some i =>
    cases he : p.endpoint M q with
    | none => simp [Wiring.pull,he] at h
    | some u =>
      cases hu : M.query u with
      | none => simp [Wiring.pull,he,hu] at h
      | some j =>
        have hj : p.tap j = some i := by simpa [Wiring.pull,he,hu] using h
        obtain ⟨t,ht⟩ := front_iff.mp he
        obtain ⟨hr,hs⟩ := skip ht x
        refine ⟨t+1,?_,?_⟩
        · rw [split_run,hr]
          change SkipProgram.step M (p.bit x) u = _
          simp only [SkipProgram.step,h,hu]
          exact (Wiring.variable_step he hu hj x).2.symm
        · rw [split_read,image_union,hr,hs]
          ext i'
          simp [SkipProgram.read,here,h,hu,Wiring.mem_support,hj,eq_comm]

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
