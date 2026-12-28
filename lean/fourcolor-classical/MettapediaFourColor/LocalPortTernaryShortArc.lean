import MettapediaFourColor.LocalPortTernaryExposed

/-!
# Four low neighbours of a pentagon with pentagons at the ends
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

open Fin.NatCast

def shortArc (a b : ℕ) : Layout 0 (a+b+2+2) :=
  let w : Fin 5 → ℕ := ![1,a,b,1,0]
  ⟨w,fun i => Arc.atSlot (Row.count w i.val)⟩

theorem shortArc_span {a b : ℕ} (u : 0 < a) (v : 0 < b) :
    Arc.Span (shortArc a b) := by
  refine ⟨?_,?_,fun _ => rfl⟩
  · intro i ne
    fin_cases i
    · exact Nat.zero_lt_one
    · exact u
    · exact v
    · exact Nat.zero_lt_one
    · exact (ne rfl).elim
  simp [Row.count,shortArc,Finset.sum_filter,Fin.sum_univ_succ]
  omega

set_option maxRecDepth 32768 in
theorem shortArc_test {a b : ℕ} (u : a = 1 ∨ a = 2)
    (v : b = 1 ∨ b = 2) :
    check (a+b+2+1) (sweep (a+b+2+1) (exposed (shortArc a b))
      (rounds (a+b+2+1) 3)) = 0 := by
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;>
    decide +kernel

theorem shortArc_repair {a b : ℕ} (u : a = 1 ∨ a = 2)
    (v : b = 1 ∨ b = 2) :
    ∀ w, Proper w → Reaches (Arc.Ready (shortArc a b)) w :=
  exposed_repair _ _ (shortArc_test u v)

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
