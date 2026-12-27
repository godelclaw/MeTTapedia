import MettapediaFourColor.LocalPortHeightCompletion
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Distant monochrome edges force long changes

Alternating signs on the ordinary edges give the orientation of a
height. Its magnitude drops by two per step and bottoms out at one.
All the other exceptional edges have both ends at this bottom level.
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} {G : SimpleGraph V} {x y i j : V} {n d : ℕ} {w : V → ℤ}
  {b : Bool}
variable {r : V → F2}

def Isolated (G : SimpleGraph V) (r : V → F2) (x y : V) (d : ℕ) :=
  (req G r).Adj x y ∧
  ∀ i j, (req G r).Adj i j → s(i, j) ≠ s(x, y) → d ≤ min (G.dist x i) (G.dist y i)

def altitude (G : SimpleGraph V) (x y : V) (d : ℕ) (i : V) : ℤ :=
  2 * ((d - min (G.dist x i) (G.dist y i) : ℕ) : ℤ) + 1

def heights (G : SimpleGraph V) (r : V → F2) (x y : V) (d : ℕ) (i : V) : ℤ :=
  if r i = r x then altitude G x y d i else -altitude G x y d i

theorem level (x y : V) (d : ℕ) (e : G.Adj i j) :
    altitude G x y d i ≤ altitude G x y d j + 2 := by
  have a := e.reachable.dist_triangle_right x
  have b := e.reachable.dist_triangle_right y
  rw [dist_eq_one_iff_adj.mpr e] at a b
  unfold altitude
  omega

theorem Isolated.gauge (h : Isolated G r x y d) :
    Gauge G x y (2*d+1) (heights G r x y d) := by
  constructor
  · simp [heights,altitude]
  · simp [heights,altitude,show r y = r x from h.1.2.symm]
  intro i j e n
  by_cases t : r i = r j
  · have u := h.2 i j ⟨e,t⟩ n
    have v := h.2 j i ⟨e.symm,t.symm⟩ (by rw [Sym2.eq_swap]; exact n)
    unfold heights altitude
    split_ifs <;> omega
  have u := level x y d e
  have v := level x y d e.symm
  have z : r i = r x ↔ r j ≠ r x := by
    exact (show ∀ x y z : F2, x ≠ y → (x = z ↔ y ≠ z) by decide +kernel) _ _ _ t
  unfold heights
  by_cases a : r i = r x
  · rw [ite_eq_left a,ite_eq_right (z.mp a)]
    omega
  rw [ite_eq_right a,ite_eq_left (Classical.byContradiction fun c => a (z.mpr c))]
  omega

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  {p q : Sym2 V → Ink} {a : Ink}

theorem Isolated.freeze (h : Isolated G r x y d)
    (cubic : ∀ i, G.degree i = 3) (start : EqualArms G x y p a)
    (walk : Relation.ReflTransGen (Edit G x y (2*d)) p q) :
    Uniform G x y a q :=
  (h.gauge.keep cubic start (Nat.lt_succ_self _) walk).2

theorem Isolated.required (h : Isolated G r x y d)
    (cubic : ∀ i, G.degree i = 3) (start : EqualArms G x y p a)
    (walk : Relation.ReflTransGen (Edit G x y n) p q)
    (e : G.Adj x i) (f : G.Adj x j) (iy : i ≠ y) (jy : j ≠ y)
    (split : q s(x, i) ≠ q s(x, j)) : 2*d+1 ≤ n :=
  h.gauge.required cubic start walk e f iy jy split

end
end FourColor.Augment.Local.Port.Height
