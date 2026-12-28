import MettapediaFourColor.StraightBranchShield

/-!
# Two or three singletons cannot overload a heptagon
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

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

variable {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)

include geo dh row
attribute [local irreducible] net parcel bonus

omit [Fintype W] in
theorem two_isolated [Finite W]
    (a : G.degree (r 0) ≠ 5) (b : G.degree (r 1) = 5)
    (c : G.degree (r 2) ≠ 5) (d : G.degree (r 3) ≠ 5)
    (e : G.degree (r 4) ≠ 5) (f : G.degree (r 5) ≠ 5) (g : G.degree (r 6) = 5) :
    ∑ i, net G h (r i) ≤ 10 := by
  have one : net G h (r 1) = 2 + (bonus G (r 1) : ℤ) := alone5 geo dh (row.add 1) a b c
  have six : net G h (r 6) = 2 + (bonus G (r 6) : ℤ) := alone5 geo dh (row.add 6) f g a
  have two : net G h (r 2) = 0 := at_space geo (row.add 2) c (.inr d)
  have three : net G h (r 3) = 0 := at_space geo (row.add 3) d (.inr e)
  have four : net G h (r 4) = 0 := at_space geo (row.add 4) e (.inl d)
  have five : net G h (r 5) = 0 := at_space geo (row.add 5) f (.inl e)
  have := two_separate (G := G) (h := r 0) (x := r 6) (y := r 1)
  rw [sum7, land geo dh row a g b]
  omega

theorem three_isolated (ok : Clear R)
    (a : G.degree (r 0) ≠ 5) (b : G.degree (r 1) = 5)
    (c : G.degree (r 2) ≠ 5) (d : G.degree (r 3) ≠ 5)
    (e : G.degree (r 4) = 5) (f : G.degree (r 5) ≠ 5) (g : G.degree (r 6) = 5) :
    ∑ i, net G h (r i) ≤ 10 := by
  have l (u : Tag G (r 4)) : Aim G (r 4) (r 5) :=
    (aims geo dh (row.add 4) ok.shape.clean e d f u).2
  have m (u : Tag G (r 6)) : Aim G (r 6) (r 5) ∧ Aim G (r 6) (r 0) :=
    aims geo dh (row.add 6) ok.shape.clean g f a u
  have n (u : Tag G (r 1)) : Aim G (r 1) (r 0) :=
    (aims geo dh (row.add 1) ok.shape.clean b a c u).1
  have cost := three_separate l m n (plain_middle geo dh row ok a b e f g)
    (fun s t => (arms geo dh row ok.still t.1 b e s.1 g).1 s.2 t.2)
    (fun s t => (arms geo dh row ok.still t.1 b e s.1 g).2.1 s.2 t.2)
    (fun t s => (arms geo dh row ok.still t.1 b e s.1 g).2.2 t.2 s.2)
  have one : net G h (r 1) = 2 + (bonus G (r 1) : ℤ) := alone5 geo dh (row.add 1) a b c
  have six : net G h (r 6) = 2 + (bonus G (r 6) : ℤ) := alone5 geo dh (row.add 6) f g a
  have four : net G h (r 4) = 2 + (bonus G (r 4) : ℤ) := alone5 geo dh (row.add 4) d e f
  have two : net G h (r 2) = 0 := at_space geo (row.add 2) c (.inr d)
  have three : net G h (r 3) = 0 := at_space geo (row.add 3) d (.inl c)
  have five : net G h (r 5) ≤ (parcel G (r 5) (r 4) (r 6) : ℤ) :=
    (land geo dh (row.add 5) f e g).le.trans (sub_le_self _ (Int.natCast_nonneg _))
  rw [sum7, land geo dh row a g b]
  omega

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
