import MettapediaFourColor.StraightPoleHingeLimit

/-!
# Two gaps around a common pentagon

The three base fees cost six. A triangle bonus consumes two more
units but also points an arm through a gap. Two arms can send three
units through one gap only by ruling out the other gap altogether.
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t : W}

theorem badgeless (b : ¬ Badge G p) : extra G p = 0 := by simp [extra, b]

theorem discounted (e : Badge G x) : cargo G h x y ≤ 2 :=
  le_of_not_gt fun t => (cargo_full t).2.2.1 e

theorem two_singles :
    extra G x + extra G y + cargo G h x y ≤ 6 := by
  by_cases b : Badge G x
  · have := discounted (h := h) (y := y) b
    have := extra_le (G := G) (p := y)
    have := extra_le (G := G) (p := x)
    omega
  rw [badgeless b]
  have := extra_le (G := G) (p := y)
  have := cargo_le (G := G) (h := h) (x := x) (y := y)
  omega

theorem three_singles
    (left : Badge G u → Aim G u g) (centre : Badge G v → Aim G v g ∧ Aim G v a)
    (right : Badge G p → Aim G p a)
    (outer : Aim G u g → ¬ Aim G p a)
    (forward : Aim G u g → ¬ Aim G v a)
    (back : Aim G p a → ¬ Aim G v g) :
    extra G u + extra G v + extra G p + cargo G g u v + cargo G a v p ≤ 4 := by
  by_cases l : Badge G u
  · have x := left l
    have y := outer x
    have z := forward x
    rw [badgeless (show ¬ Badge G p from fun b => y (right b)),
      badgeless (show ¬ Badge G v from fun b => z (centre b).2), cargo_clear z y]
    simpa using Nat.add_le_add (extra_le (G := G) (p := u)) (discounted (h := g) (y := v) l)
  rw [badgeless l]
  by_cases r : Badge G p
  · have x := right r
    have y : ¬ Aim G u g := fun t => outer t x
    have z := back x
    rw [badgeless (show ¬ Badge G v from fun b => z (centre b).1), cargo_clear y z, cargo_swap]
    simpa using Nat.add_le_add (extra_le (G := G) (p := p)) (discounted (h := a) (y := v) r)
  rw [badgeless r]
  by_cases c : Badge G v
  · obtain ⟨x, y⟩ := centre c
    have u' : ¬ Aim G u g := fun t => forward t y
    have p' : ¬ Aim G p a := fun t => back t x
    have v' := extra_le (G := G) (p := v)
    have t := cargo_single c u'
    have s := cargo_single c p'
    rw [cargo_swap (h := g)]
    omega
  rw [badgeless c]
  have tl := cargo_le (G := G) (h := g) (x := u) (y := v)
  have tr := cargo_le (G := G) (h := a) (x := v) (y := p)
  by_cases e : 2 < cargo G g u v
  · have t := (cargo_full e).1
    rw [cargo_clear (forward t) (outer t)]
    omega
  by_cases f : 2 < cargo G a v p
  · have t := (cargo_full f).2.1
    rw [cargo_clear (show ¬ Aim G u g from fun z => outer z t) (back t)]
    omega
  omega

end
end FourColor.Augment.Local.Straight.Surround.Hinge
