import MettapediaFourColor.StraightPoleMovingCorner
import MettapediaFourColor.StraightPoleSharedTip

/-!
# Opposite pentagonal extensions across a seven-seven edge
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open GeometricWheelIndependentHats (seam)
open Fin.NatCast

open Port.Dual

/-- Two shared pentagons x,y and one more pentagon across each of
the edges ax and by. There are no upper bounds on other neighbours. -/
def OppositeWings (G : SimpleGraph W) [G.LocallyFinite] : Prop :=
  ∃ a b x y t u, G.Adj a b ∧ G.Adj a x ∧ G.Adj b x ∧ G.Adj a y ∧
    G.Adj b y ∧ x ≠ y ∧ G.Adj a t ∧ G.Adj x t ∧ G.Adj b u ∧ G.Adj y u ∧
    G.degree a = 7 ∧ G.degree b = 7 ∧ G.degree x = 5 ∧ G.degree y = 5 ∧
    G.degree t = 5 ∧ G.degree u = 5

variable (d : G.Dart) (hub : G.degree d.fst = 2 + 5)
local notation "P" => (fun i : Index 2 => places R d i)

include geo hub in
theorem two_corners (ax : G.Adj d.fst x) (bx : G.Adj (P 1) x)
    (ay : G.Adj d.fst y) (by' : G.Adj (P 1) y) (ne : x ≠ y) :
    (x = P 0 ∧ y = P 2) ∨ (x = P 2 ∧ y = P 0) := by
  have choose : ∀ {p}, G.Adj d.fst p → G.Adj (P 1) p → p = P 0 ∨ p = P 2 := by
    intro p ap bp
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic hub ap
    change G.Adj (petal R d (-(1 : Index 2))) (petal R d i) at bp
    rcases (petal_edge_iff R d geo.cyclic hub geo.triangular geo.triangle_facial _ _).mp bp with l|l
    · left
      exact congrArg (petal R d) (show i = -(0 : Index 2) by rw [l]; decide)
    right
    exact congrArg (petal R d) (show i = -(2 : Index 2) by
      exact add_right_cancel (b := 1) (l.symm.trans (by decide)))
  have dis : ∀ i, x = P i → y = P i → False := fun _ h k => ne (h.trans k.symm)
  rcases choose ax bx with h|h
  · exact .inl ⟨h,(choose ay by').resolve_left (dis _ h)⟩
  exact .inr ⟨h,(choose ay by').resolve_right (dis _ h)⟩

include geo hub in
theorem far_petal (i j : Index 2) (side : G.Adj (P i) (P 1))
    (along : G.Adj (P i) (P j)) (at' : G.Adj d.fst t) (tip : G.Adj (P i) t)
    (db : G.degree (P 1) = 7) (dt : G.degree t = 5) (ne : (1 : Index 2) ≠ j) :
    G.degree (P j) = 5 := by
  have eq : P j = t := second_side geo (petal_adjacent R d (-i))
    (petal_adjacent R d _) side (petal_adjacent R d _) along at' tip
    (fun e => ne (neg_injective (petal_injective R d geo.cyclic hub e)))
    (fun e => by
      change P 1 = t at e
      rw [← e,db] at dt
      contradiction)
  exact eq.symm ▸ dt

end
end FourColor.Augment.Local.Straight.Surround
