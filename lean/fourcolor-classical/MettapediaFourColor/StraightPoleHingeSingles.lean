import MettapediaFourColor.StraightPoleHingeBonuses

/-!
# The two crowded arrangements consisting only of singleton pentagons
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

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t : W}

variable {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)

include geo dh row
omit [Fintype W] in
theorem single_charge [Finite W] (l : G.degree (r 6) ≠ 5) (m : G.degree (r 0) = 5)
    (n : G.degree (r 1) ≠ 5) :
    slot G h (r 0) = 2 + (extra G (r 0) : ℤ) := by
  rw [occupied geo dh row m]
  simp [arm, l, n]

attribute [local irreducible] slot cargo extra

omit [Fintype W] in
theorem two_only [Finite W]
    (a : G.degree (r 0) ≠ 5) (b : G.degree (r 1) = 5)
    (c : G.degree (r 2) ≠ 5) (d : G.degree (r 3) ≠ 5)
    (e : G.degree (r 4) ≠ 5) (f : G.degree (r 5) ≠ 5) (g : G.degree (r 6) = 5) :
    ∑ i, slot G h (r i) ≤ 10 := by
  have one : slot G h (r 1) = 2 + (extra G (r 1) : ℤ) := single_charge geo dh (row.add 1) a b c
  have six : slot G h (r 6) = 2 + (extra G (r 6) : ℤ) := single_charge geo dh (row.add 6) f g a
  have two : slot G h (r 2) = 0 := Hinge.space geo (row.add 2) c (.inr d)
  have three : slot G h (r 3) = 0 := Hinge.space geo (row.add 3) d (.inr e)
  have four : slot G h (r 4) = 0 := Hinge.space geo (row.add 4) e (.inl d)
  have five : slot G h (r 5) = 0 := Hinge.space geo (row.add 5) f (.inl e)
  have := two_singles (G := G) (h := r 0) (x := r 6) (y := r 1)
  rw [sum7, landing geo dh row a g b]
  omega

theorem three_only (still : Still R)
    (a : G.degree (r 0) ≠ 5) (b : G.degree (r 1) = 5)
    (c : G.degree (r 2) ≠ 5) (d : G.degree (r 3) ≠ 5)
    (e : G.degree (r 4) = 5) (f : G.degree (r 5) ≠ 5) (g : G.degree (r 6) = 5) :
    ∑ i, slot G h (r i) ≤ 10 := by
  have l (u : Badge G (r 4)) : Aim G (r 4) (r 5) :=
    (singles geo dh (row.add 4) e d f u).2
  have m (u : Badge G (r 6)) : Aim G (r 6) (r 5) ∧ Aim G (r 6) (r 0) :=
    singles geo dh (row.add 6) g f a u
  have n (u : Badge G (r 1)) : Aim G (r 1) (r 0) :=
    (singles geo dh (row.add 1) b a c u).1
  have cost := three_singles l m n
    (fun s t => (arms geo dh row still t.1 b e s.1 g).1 s.2 t.2)
    (fun s t => (arms geo dh row still t.1 b e s.1 g).2.1 s.2 t.2)
    (fun t s => (arms geo dh row still t.1 b e s.1 g).2.2 t.2 s.2)
  have one : slot G h (r 1) = 2 + (extra G (r 1) : ℤ) := single_charge geo dh (row.add 1) a b c
  have six : slot G h (r 6) = 2 + (extra G (r 6) : ℤ) := single_charge geo dh (row.add 6) f g a
  have four : slot G h (r 4) = 2 + (extra G (r 4) : ℤ) := single_charge geo dh (row.add 4) d e f
  have two : slot G h (r 2) = 0 := Hinge.space geo (row.add 2) c (.inr d)
  have three : slot G h (r 3) = 0 := Hinge.space geo (row.add 3) d (.inl c)
  have five : slot G h (r 5) ≤ (cargo G (r 5) (r 4) (r 6) : ℤ) :=
    (landing geo dh (row.add 5) f e g).le.trans (sub_le_self _ (Int.natCast_nonneg _))
  rw [sum7, landing geo dh row a g b]
  omega

end
end FourColor.Augment.Local.Straight.Surround.Hinge
