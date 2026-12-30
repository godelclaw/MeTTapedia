import Mettapedia.Combinatorics.WitnessRigidity.FiberReserveStep

/-!
# Guarded simulation gives globally read-once branches
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
open Finset CrossRead SkipProgram ResidualMemory FiberMonitor
open scoped Classical

noncomputable section


variable {I Q B : Type} {M : Machine I Q} {q : Q} {x y : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {U V : Finset I}

variable (C : Guard I B f) (M : Machine I Q)

theorem simulate (hf : On M f) (x : Bits I) (t : ℕ) :
    (Allows C M x t → atState (guarded C M) x t = marked C M x t ∧
      seen (guarded C M) x t = seen M x t) ∧
    (¬ Allows C M x t → atState (guarded C M) x t = none) := by
  induction t with
  | zero =>
    have he : Allows C M x 0 ↔ C.start ≠ none := by
      simp [Allows,seen,SkipProgram.read,C.empty]
    simp [he,atState,marked,seen,guarded,run,encode,SkipProgram.read,C.empty]
  | succ t ih =>
    rw [increment]
    by_cases h : Allows C M x t
    · obtain ⟨hs,hr⟩ := ih.1 h
      have hh := h _ le_rfl
      have hq : (guarded C M).query (atState (guarded C M) x t) =
          M.query (atState M x t) := by rw [hs,asks C M hh]
      rw [following (guarded C M),hs,next_mark C M hf hh]
      constructor
      · intro _
        refine ⟨rfl,?_⟩
        cases he : M.query (atState M x t) with
        | none =>
          rw [(stationary M he).1,(stationary _ (hq.trans he)).1,hr]
        | some i =>
          rw [advance he,advance (hq.trans he),hr]
      intro hh
      have ht : C.mark (seen M x (t+1)) x = none := by
        by_contra he
        exact hh ⟨h,he⟩
      simp [marked,ht,encode]
    rw [following (guarded C M),ih.2 h]
    simp [step,guarded,h]

theorem free (hf : On M f) : Free (guarded C M) := by
  intro x t i hi
  by_cases h : Allows C M x t
  · obtain ⟨hs,hr⟩ := (simulate C M hf x t).1 h
    rw [hs,asks C M (h t le_rfl)] at hi
    rw [hr]
    exact fresh C M hf (h t le_rfl) hi
  rw [(simulate C M hf x t).2 h] at hi
  contradiction

theorem wins (hf : On M f) (x : Bits I) : Wins (guarded C M) x ↔
    ∃ t, Allows C M x t ∧ accept M (atState M x t) := by
  apply exists_congr
  intro t
  by_cases h : Allows C M x t
  · rw [(simulate C M hf x t).1 h |>.1]
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (h t le_rfl)
    simp [marked,encode,ha,h,guarded,accept]
  rw [(simulate C M hf x t).2 h]
  simp [guarded,accept,h]
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
