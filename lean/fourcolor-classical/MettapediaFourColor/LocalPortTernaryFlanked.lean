import MettapediaFourColor.LocalPortTernaryExposed

/-!
# Five low neighbours of a hexagon with pentagons at the ends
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

def flanked (a b c : ℕ) : Layout 1 (a+b+c+2+2) :=
  let w : Fin 6 → ℕ := ![1,a,b,c,1,0]
  ⟨w,fun i => Arc.atSlot (Row.count w i.val)⟩

theorem flanked_span {a b c : ℕ} (u : 0 < a) (v : 0 < b) (t : 0 < c) :
    Arc.Span (flanked a b c) := by
  refine ⟨?_,?_,fun _ => rfl⟩
  · intro i ne
    fin_cases i
    · exact Nat.zero_lt_one
    · exact u
    · exact v
    · exact t
    · exact Nat.zero_lt_one
    · exact (ne rfl).elim
  simp [Row.count,flanked,Finset.sum_filter,Fin.sum_univ_succ]
  omega

set_option maxRecDepth 32768 in
theorem flanked_test {a b c : ℕ} (u : a = 1 ∨ a = 2)
    (v : b = 1 ∨ b = 2) (t : c = 1 ∨ c = 2) :
    check (a+b+c+2+1) (sweep (a+b+c+2+1) (exposed (flanked a b c))
      (rounds (a+b+c+2+1) 4)) = 0 := by
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> rcases t with rfl|rfl <;>
    decide +kernel

theorem flanked_repair {a b c : ℕ} (u : a = 1 ∨ a = 2)
    (v : b = 1 ∨ b = 2) (t : c = 1 ∨ c = 2) :
    ∀ w, Proper w → Reaches (Arc.Ready (flanked a b c)) w :=
  exposed_repair _ _ (flanked_test u v t)

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
