import MettapediaFourColor.LocalPortDiamondColumn

/-!
# Arbitrarily many columns with one shared carry tuple
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

namespace Binary

inductive Stream : Carries → ℕ → ℕ → ℕ → Prop
  | endAt : Stream start 0 0 0
  | emit {i : Carries} {a b c : ℕ} (ok : Bits i) (lo : Agree i (a % 2) (b % 2) (c % 2))
      (rest : Stream (next i (a % 2) (b % 2) (c % 2)) (a / 2) (b / 2) (c / 2)) :
      Stream i a b c

variable {i : Carries} {a b c : ℕ}

theorem finite_columns {i : Carries} {a b c : ℕ} (ok : Bits i) (eq : left i a b c = right i b) :
    Stream i a b c := by
  by_cases z : left i a b c = 0
  · have u : a = 0 ∧ b = 0 ∧ c = 0 ∧ i = start := by
      cases i
      simp only [left,right,start,Carries.mk.injEq] at *
      omega
    obtain ⟨rfl,rfl,rfl,rfl⟩ := u
    exact .endAt
  have f := advance (i := i) (a := a) (b := b) (c := c)
  apply Stream.emit ok (low eq)
  refine finite_columns (next_bits ok (by omega) (by omega) (by omega)) ?_
  rw [f.1,f.2,eq]
termination_by left i a b c
decreasing_by rw [f.1]; omega

/-- All six wires of the next carry are shared with the next column. -/
theorem Stream.read (run : Stream i a b c) (initial : Range i) :
    2 * (a : ℤ) + c + delta i = b := by
  induction run with
  | endAt => decide
  | @emit i a b c _ lo _ ih =>
    obtain ⟨valid,eq⟩ := column initial lo (by omega) (by omega) (by omega)
    have full := ih valid
    omega

theorem read_zero (run : Stream start a b c) : 2 * a + c = b := by
  have ini : Range start := by unfold Range delta start; decide
  have h := run.read ini
  simp only [delta] at h
  omega

/-- L is the count at the shared flank. Opposite the diamond input B,
the second flank has value M and is at least B. -/
theorem of_flanks {A B L M : ℤ} (a : 0 ≤ A) (b : 0 ≤ B)
    (diamond : L = (A + B) + A) (sum : L + M = 3 * B) (side : B ≤ M) :
    Stream start A.toNat B.toNat (M - B).toNat := by
  apply finite_columns
  · unfold Bits start
    decide
  dsimp only [start,left,right]
  omega

end Binary

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
