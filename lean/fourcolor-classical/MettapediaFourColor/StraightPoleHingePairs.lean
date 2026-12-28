import MettapediaFourColor.StraightPoleHingeSingles

/-!
# A pair facing a triple or two singletons

When the pair has an extra pentagon, the tripod or fork supplies
an exchange. Without it both ends send the undiscounted rate.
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
theorem start_run [Finite W] (l : G.degree (r 6) ≠ 5) (m : G.degree (r 0) = 5)
    (n : G.degree (r 1) = 5) : slot G h (r 0) = 3 := by
  rw [occupied geo dh row m]
  simp [arm, l, n]

omit [Fintype W] in
theorem end_run [Finite W] (l : G.degree (r 6) = 5) (m : G.degree (r 0) = 5)
    (n : G.degree (r 1) ≠ 5) : slot G h (r 0) = 3 := by
  rw [occupied geo dh row m]
  simp [arm, l, n]

omit [Fintype W] in
theorem interior [Finite W] (l : G.degree (r 6) = 5) (m : G.degree (r 0) = 5)
    (n : G.degree (r 1) = 5) : slot G h (r 0) = 4 := by
  rw [occupied geo dh row m]
  simp [arm, l, n]

attribute [local irreducible] slot cargo extra

theorem facing_three (still : Still R)
    (a : G.degree (r 0) = 5) (b : G.degree (r 1) = 5)
    (c : G.degree (r 2) = 5) (d : G.degree (r 3) ≠ 5)
    (e : G.degree (r 4) = 5) (f : G.degree (r 5) = 5) (g : G.degree (r 6) ≠ 5) :
    ∑ i, slot G h (r i) ≤ 10 := by
  have off : ¬ Bump G (r 4) (r 5) := fun t => still.closed
    ⟨h, .inr (.inr (.inr (.inr (tripod geo dh row a b c e f t))))⟩
  have e' : ¬ Badge G (r 4) := fun t => off (t.pair (row.edge geo.triangular 4) f).1
  have f' : ¬ Badge G (r 5) := by
    intro t
    obtain ⟨z, x, y, w⟩ := (t.pair (row.edge geo.triangular 4).symm e).1
    exact off ⟨z, y, x, w⟩
  have a' : ¬ Badge G (r 0) := triple_right geo (row.add 6) a b c
  have c' : ¬ Badge G (r 2) := triple_left geo (row.add 3) c b a
  have three : slot G h (r 3) = -3 := by
    have bill : slot G h (r 3) =
        -(toll (G.degree (r 1) = 5) (G.degree (r 5) = 5) (Badge G (r 2)) (Badge G (r 4)) : ℤ) :=
      (outgoing geo dh (row.add 3) still.quiet d c e (.inl b)).2.2
    simpa [toll, b, f, c', e'] using bill
  have six : slot G h (r 6) = -3 := by
    have bill : slot G h (r 6) =
        -(toll (G.degree (r 4) = 5) (G.degree (r 1) = 5) (Badge G (r 5)) (Badge G (r 0)) : ℤ) :=
      (outgoing geo dh (row.add 6) still.quiet g f a (.inl e)).2.2
    simpa [toll, e, b, a', f'] using bill
  have zero := start_run geo dh row g a b
  have one : slot G h (r 1) = 4 := interior geo dh (row.add 1) a b c
  have two : slot G h (r 2) = 3 := end_run geo dh (row.add 2) b c d
  have four : slot G h (r 4) = 3 := start_run geo dh (row.add 4) d e f
  have five : slot G h (r 5) = 3 := end_run geo dh (row.add 5) e f g
  rw [sum7]
  omega

theorem facing_two (still : Still R)
    (a : G.degree (r 0) ≠ 5) (b : G.degree (r 1) = 5)
    (c : G.degree (r 2) ≠ 5) (d : G.degree (r 3) = 5)
    (e : G.degree (r 4) = 5) (f : G.degree (r 5) ≠ 5) (g : G.degree (r 6) = 5) :
    ∑ i, slot G h (r i) ≤ 10 := by
  have p : ¬ Badge G (r 1) := unmarked geo dh (row.add 1) still.quiet b a c (.inl ⟨d, e⟩)
  have q : ¬ Badge G (r 6) := unmarked geo dh (row.add 6) still.quiet g f a (.inr ⟨e, d⟩)
  have one : slot G h (r 1) = 2 + (extra G (r 1) : ℤ) := single_charge geo dh (row.add 1) a b c
  have six : slot G h (r 6) = 2 + (extra G (r 6) : ℤ) := single_charge geo dh (row.add 6) f g a
  have three : slot G h (r 3) = 3 := start_run geo dh (row.add 3) c d e
  have four : slot G h (r 4) = 3 := end_run geo dh (row.add 4) d e f
  have two : slot G h (r 2) ≤ -1 := down geo dh (row.add 2) still.quiet c b d (.inr e)
  have five : slot G h (r 5) ≤ -1 := down geo dh (row.add 5) still.quiet f e g (.inl d)
  have off1 := badgeless p
  have off6 := badgeless q
  rw [sum7, landing geo dh row a g b]
  by_cases high : 2 < cargo G (r 0) (r 6) (r 1)
  · obtain ⟨⟨da, v⟩, ⟨_, u⟩, _⟩ := cargo_full high
    have bare : ¬ Badge G (r 3) := fun t => still.closed
      ⟨h, .inr (.inr (.inr (.inl
        (fork geo dh row da b e g d (t.pair (row.edge geo.triangular 3) e).1 u v))))⟩
    have cost : slot G h (r 2) =
        -(toll (G.degree (r 0) = 5) (G.degree (r 4) = 5) (Badge G (r 1)) (Badge G (r 3)) : ℤ) :=
      (outgoing geo dh (row.add 2) still.quiet c b d (.inr e)).2.2
    have more : slot G h (r 2) = -2 := by simpa [toll, a, e, bare] using cost
    have := cargo_le (G := G) (h := r 0) (x := r 6) (y := r 1)
    omega
  omega

end
end FourColor.Augment.Local.Straight.Surround.Hinge
