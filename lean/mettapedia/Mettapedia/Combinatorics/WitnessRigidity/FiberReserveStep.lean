import Mettapedia.Combinatorics.WitnessRigidity.FiberReserveGuard

/-!
# One probe in a guarded simulation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
open Finset CrossRead SkipProgram ResidualMemory FiberMonitor
open scoped Classical

noncomputable section


variable {I Q B : Type} {M : Machine I Q} {q : Q} {x y : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {U V : Finset I}

variable (C : Guard I B f) (M : Machine I Q)

theorem stationary (he : M.query (atState M x t) = none) :
    seen M x (t+1) = seen M x t ∧ atState M x (t+1) = atState M x t := by
  constructor
  · unfold atState at he
    unfold seen
    rw [split_read]
    simp [SkipProgram.read,here,he]
  simp [following,step,he]

theorem next_mark (hf : On M f) (h : C.mark (seen M x t) x ≠ none) :
    step (guarded C M) x (marked C M x t) = marked C M x (t+1) := by
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp h
  cases he : M.query (atState M x t) with
  | none =>
    obtain ⟨hr,hs⟩ := stationary M he
    simp [step,marked,guarded,encode,hr,hs,ha,he]
  | some i =>
    have hh := C.update ha (fresh C M hf h he)
    unfold marked
    rw [advance he,hh,following]
    simp [guarded,step,encode,he,ha]

theorem asks (h : C.mark (seen M x t) x ≠ none) :
    (guarded C M).query (marked C M x t) = M.query (atState M x t) := by
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp h
  simp [guarded,marked,encode,ha]

theorem increment : Allows C M x (t+1) ↔
    Allows C M x t ∧ C.mark (seen M x (t+1)) x ≠ none := by
  constructor
  · exact fun h => ⟨fun k hk => h k (by omega),h _ le_rfl⟩
  rintro ⟨h,hh⟩ k hk
  rcases Nat.eq_or_lt_of_le hk with rfl|hl
  · exact hh
  exact h k (by omega)
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
