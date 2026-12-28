import MettapediaFourColor.StraightBranchGap

/-!
# With three isolated fives the combined bonuses and receipts cost at most four
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

theorem bare (b : ¬ Tag G p) : bonus G p = 0 := by simp [bonus, b]

theorem wing_half (e : Tag G x) : parcel G h x y ≤ 2 :=
  le_of_not_gt fun t => (parcel_full t).2.2.1 e

theorem two_separate :
    bonus G x + bonus G y + parcel G h x y ≤ 6 := by
  by_cases b : Tag G x
  · have := wing_half (h := h) (y := y) b
    have := bonus_le (G := G) (p := y)
    have := bonus_le (G := G) (p := x)
    omega
  rw [bare b]
  have := bonus_le (G := G) (p := y)
  have := parcel_le (G := G) (h := h) (x := x) (y := y)
  omega

theorem three_separate
    (left : Tag G u → Aim G u g) (centre : Tag G v → Aim G v g ∧ Aim G v a)
    (right : Tag G p → Aim G p a)
    (plain : Tag G v → Badge G v) (outer : Aim G u g → ¬ Aim G p a)
    (forward : Aim G u g → ¬ Aim G v a)
    (back : Aim G p a → ¬ Aim G v g) :
    bonus G u + bonus G v + bonus G p + parcel G g u v + parcel G a v p ≤ 4 := by
  by_cases l : Tag G u
  · have x := left l
    have y := outer x
    have z := forward x
    rw [bare (show ¬ Tag G p from fun b => y (right b)),
      bare (show ¬ Tag G v from fun b => z (centre b).2), parcel_clear z y]
    simpa using Nat.add_le_add (bonus_le (G := G) (p := u)) (wing_half (h := g) (y := v) l)
  rw [bare l]
  by_cases r : Tag G p
  · have x := right r
    have y : ¬ Aim G u g := fun t => outer t x
    have z := back x
    rw [bare (show ¬ Tag G v from fun b => z (centre b).1), parcel_clear y z, parcel_swap]
    simpa using Nat.add_le_add (bonus_le (G := G) (p := p)) (wing_half (h := a) (y := v) r)
  rw [bare r]
  by_cases c : Tag G v
  · obtain ⟨x, y⟩ := centre c
    have u' : ¬ Aim G u g := fun t => forward t y
    have p' : ¬ Aim G p a := fun t => back t x
    have v' := bonus_le (G := G) (p := v)
    have t := parcel_single (plain c) u'
    have s := parcel_single (plain c) p'
    rw [parcel_swap (h := g)]
    omega
  rw [bare c]
  have tl := parcel_le (G := G) (h := g) (x := u) (y := v)
  have tr := parcel_le (G := G) (h := a) (x := v) (y := p)
  by_cases e : 2 < parcel G g u v
  · have t := (parcel_full e).1
    rw [parcel_clear (forward t) (outer t)]
    omega
  by_cases f : 2 < parcel G a v p
  · have t := (parcel_full f).2.1
    rw [parcel_clear (show ¬ Aim G u g from fun z => outer z t) (back t)]
    omega
  omega

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
