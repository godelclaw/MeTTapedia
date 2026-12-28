import MettapediaFourColor.LocalPortThreeFivesLabels

/-!
# Six vertex appearances and two edge appearances
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k : Fin 6}

open Vertex


def row (a b x : Ink) (t : Fin 3) : Fin 6 → Bool :=
  ![decide (x = one ∨ x = 0), decide (x = one ∨ x = a), decide (x = one ∨ x = b),
    member a b x t 0, member a b x t 1, member a b x t 2]

abbrev wt (P : Bool) : ℕ := if P then 1 else 0

def score (f : Fin 6 → Bool) : ℕ :=
  wt (f 0) + wt (f 1) + wt (f 2) + wt (f 3) + wt (f 4) + wt (f 5)

theorem score_eq (f : Fin 6 → Bool) : score f = ∑ i, wt (f i) := by
  simp only [score,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

def colourPrice (a x : Ink) := if x = one then 3 else if x = 0 then 3 else
  if x = a then 2 else 4

def edgePrice (a x y : Ink) := if x = one ∨ y = one then 1 else
  if x = a ∨ y = a then if x = 0 ∨ y = 0 then 0 else 1 else 2

theorem single_row : ∀ a b x t, Free a → Free b → a ≠ b →
    score (row a b x t) = colourPrice a x := by decide +kernel

theorem double_row : ∀ a b x y t u, Free a → Free b → a ≠ b → x ≠ y →
    ((x = 0 ∨ x = a) → (y = 0 ∨ y = a) → t = u) →
    score (fun i => row a b x t i && row a b y u i) = edgePrice a x y := by
  decide +kernel

theorem total_vertex : ∀ a b x, Free a → Free b → a ≠ b →
    colourPrice a x + colourPrice b x = 6 := by decide +kernel

theorem total_edge : ∀ a b x y, Free a → Free b → a ≠ b → x ≠ y →
    edgePrice a x y + edgePrice b x y = 2 := by decide +kernel

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
