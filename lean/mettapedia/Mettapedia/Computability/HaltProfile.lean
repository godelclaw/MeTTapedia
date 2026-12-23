import Mettapedia.Computability.HaltReadout

/-!
# Exactly the distinctions observable in bounded output tests
-/

namespace Mettapedia.Computability.Halt

open Turing StateTransition
variable {tm : FinTM2} {c : tm.Cfg} {s : List (tm.Γ tm.k₁)}
  {l : List (tm.Γ tm.k₀)} {m : ℕ}


variable {initial : tm.σ → Bool}

/-- A stop flag and optional clean output. A dirty halt and a timeout are distinct. -/
def profile (tm : FinTM2) (initial : tm.σ → Bool) (l : List (tm.Γ tm.k₀)) (m : ℕ) :=
  ((cutoff tm l m).l.isNone,read tm initial l m)

theorem profile_iff (hi : ∀ v, initial v = true ↔ v = tm.initialState)
    (u : List (tm.Γ tm.k₀)) (n : ℕ) :
    profile tm initial l m = profile tm initial u n ↔
      (∀ w, Nonempty (TM2OutputsInTime tm l (some w) m) ↔
        Nonempty (TM2OutputsInTime tm u (some w) n)) ∧
      (Nonempty (TM2OutputsInTime tm l none (m+1)) ↔
        Nonempty (TM2OutputsInTime tm u none (n+1))) := by
  simp only [profile,Prod.mk.injEq,absent,← read_iff hi,← Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨hl,hr⟩
    rw [hl,hr]
    simp
  rintro ⟨hr,hl⟩
  refine ⟨Bool.eq_iff_iff.mpr hl,?_⟩
  cases h : read tm initial l m with
  | some w => exact ((hr w).mp h).symm
  | none =>
    cases hk : read tm initial u n with
    | none => rfl
    | some w => exact h.symm.trans ((hr w).mpr hk)

theorem simultaneous (h : TM2OutputsInTime tm l (some s) m) :
    Nonempty (TM2OutputsInTime tm l none (m+1)) := by
  apply absent.mpr
  rw [at_cutoff.mp ⟨h⟩]
  rfl

end Mettapedia.Computability.Halt
