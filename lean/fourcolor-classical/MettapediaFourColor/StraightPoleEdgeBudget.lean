import MettapediaFourColor.StraightPoleBranchTest

/-!
# An obstruction for transfers reading only the two incident triangles
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

variable {n : ℕ}

namespace EdgeBudget

/-- Outflow from the centre to a neighbour, reading the two other
vertices in link order. Reversing the edge interchanges the sides. -/
abbrev Rate := ℕ → ℕ → ℕ → ℕ → ℤ

def atEdge (r : Rate) (v left w right : ℕ) :=
  r w v right left - r v w left right

def five (r : Rate) (a b c d e : ℕ) : ℤ :=
  1 + atEdge r 5 e a b + atEdge r 5 a b c + atEdge r 5 b c d +
    atEdge r 5 c d e + atEdge r 5 d e a

def seven (r : Rate) (a b c d e f g : ℕ) : ℤ :=
  -1 + atEdge r 7 g a b + atEdge r 7 a b c + atEdge r 7 b c d +
    atEdge r 7 c d e + atEdge r 7 d e f + atEdge r 7 e f g + atEdge r 7 f g a

/-- Count a link and its mirror. The multiplicities of the three
link types are one, two and two. No embedding of this collection
of local observations is assumed. -/
theorem sum_links (r : Rate) :
    (five r 7 5 7 5 5 + five r 5 5 7 5 7) +
    2 * (five r 7 7 7 5 5 + five r 5 5 7 7 7) +
    2 * (seven r 7 7 5 7 5 5 5 + seven r 5 5 5 7 5 7 7) = 2 := by
  unfold five seven atEdge
  omega

theorem one_positive (r : Rate) :
    0 < five r 7 5 7 5 5 ∨ 0 < five r 5 5 7 5 7 ∨
    0 < five r 7 7 7 5 5 ∨ 0 < five r 5 5 7 7 7 ∨
    0 < seven r 7 7 5 7 5 5 5 ∨ 0 < seven r 5 5 5 7 5 7 7 := by
  have := sum_links r
  omega

end EdgeBudget

end
end FourColor.Augment.Local.Straight.Surround
