import MettapediaFourColor.StraightBranchSingles

/-!
# Two discounts at a triple or a double receipt at a fork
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

include geo in
theorem not_both (guard : Guards R) (dx : G.degree x = 5) (dy : G.degree y = 5)
    (dz : G.degree z = 5) (xy : G.Adj x y) (yz : G.Adj y z) (ne : x ≠ z)
    (absent : ¬ G.Adj x z) (tx : Tag G x) (tz : Tag G z) : False := by
  obtain ⟨v, xv, yv, dv⟩ := tag_bump tx xy dy
  have mx : x ∈ band G y := in_band.mpr ⟨xy.symm, dx, v, yv, xv, dv⟩
  have mz : z ∈ band G y := in_band.mpr ⟨yz, dz, swap_bump (tag_bump tz yz.symm dy)⟩
  have mv : v ∈ band G y := in_band.mpr ⟨yv, dv, x, xy.symm, xv.symm, dx⟩
  rcases third_band mx mz ne (band_small geo guard dy) mv with rfl | rfl
  · exact xv.ne rfl
  exact absent xv

variable {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)

include geo dh row
attribute [local irreducible] net parcel bonus

theorem vs_triple (ok : Clear R)
    (a : G.degree (r 0) = 5) (b : G.degree (r 1) = 5)
    (c : G.degree (r 2) = 5) (d : G.degree (r 3) ≠ 5)
    (e : G.degree (r 4) = 5) (f : G.degree (r 5) = 5) (g : G.degree (r 6) ≠ 5) :
    ∑ i, net G h (r i) ≤ 10 := by
  have off : ¬ Bump G (r 4) (r 5) := fun t => ok.still.closed
    ⟨h, .inr (.inr (.inr (.inr (tripod geo dh row a b c e f t))))⟩
  have e' : ¬ Tag G (r 4) := fun t => off (tag_bump t (row.edge geo.triangular 4) f)
  have f' : ¬ Tag G (r 5) := fun t =>
    off (swap_bump (tag_bump t (row.edge geo.triangular 4).symm e))
  have three : net G h (r 3) = -(if Tag G (r 2) then 2 else 4 : ℤ) := by
    have bill : net G h (r 3) =
        -(rate (G.degree (r 1) = 5) (G.degree (r 5) = 5) (Badge G (r 2)) (Badge G (r 4))
          (Tag G (r 2)) (Tag G (r 4)) : ℤ) :=
      (depart geo dh (row.add 3) ok.still.quiet d c e (.inl b)).2.2
    simpa [rate, b, f, e', apply_ite Nat.cast] using bill
  have six : net G h (r 6) = -(if Tag G (r 0) then 2 else 4 : ℤ) := by
    have bill : net G h (r 6) =
        -(rate (G.degree (r 4) = 5) (G.degree (r 1) = 5) (Badge G (r 5)) (Badge G (r 0))
          (Tag G (r 5)) (Tag G (r 0)) : ℤ) :=
      (depart geo dh (row.add 6) ok.still.quiet g f a (.inl e)).2.2
    simpa [rate, e, b, f', apply_ite Nat.cast] using bill
  have no := not_both geo ok.still.guards a b c (row.edge geo.triangular 0)
    (row.edge geo.triangular 1) (row.dist.ne (by decide)) (row.no_chord geo 0 2
      (by decide) (by decide))
  have zero := first5 geo dh row g a b
  have one : net G h (r 1) = 4 := between5 geo dh (row.add 1) a b c
  have two : net G h (r 2) = 3 := last5 geo dh (row.add 2) b c d
  have four : net G h (r 4) = 3 := first5 geo dh (row.add 4) d e f
  have five : net G h (r 5) = 3 := last5 geo dh (row.add 5) e f g
  rw [sum7]
  split_ifs at three six <;> first | omega | exact (no ‹_› ‹_›).elim

theorem vs_isolated (ok : Clear R)
    (a : G.degree (r 0) ≠ 5) (b : G.degree (r 1) = 5)
    (c : G.degree (r 2) ≠ 5) (d : G.degree (r 3) = 5)
    (e : G.degree (r 4) = 5) (f : G.degree (r 5) ≠ 5) (g : G.degree (r 6) = 5) :
    ∑ i, net G h (r i) ≤ 10 := by
  have p : ¬ Tag G (r 1) :=
    untagged geo dh (row.add 1) ok.shape.clean ok.still.quiet b a c (.inl ⟨d, e⟩)
  have q : ¬ Tag G (r 6) :=
    untagged geo dh (row.add 6) ok.shape.clean ok.still.quiet g f a (.inr ⟨e, d⟩)
  have one : net G h (r 1) = 2 + (bonus G (r 1) : ℤ) := alone5 geo dh (row.add 1) a b c
  have six : net G h (r 6) = 2 + (bonus G (r 6) : ℤ) := alone5 geo dh (row.add 6) f g a
  have three : net G h (r 3) = 3 := first5 geo dh (row.add 3) c d e
  have four : net G h (r 4) = 3 := last5 geo dh (row.add 4) d e f
  have two : net G h (r 2) ≤ -1 := one_out geo dh (row.add 2) ok.still.quiet c b d (.inr e)
  have five : net G h (r 5) ≤ -1 := one_out geo dh (row.add 5) ok.still.quiet f e g (.inl d)
  have off1 := bare p
  have off6 := bare q
  rw [sum7, land geo dh row a g b]
  by_cases high : 2 < parcel G (r 0) (r 6) (r 1)
  · obtain ⟨⟨da, v⟩, ⟨_, u⟩, _⟩ := parcel_full high
    have no : ¬ Bump G (r 3) (r 4) := fun t => ok.still.closed
      ⟨h, .inr (.inr (.inr (.inl (fork geo dh row da b e g d t u v))))⟩
    have n : ¬ Badge G (r 3) := fun t => no (t.pair (row.edge geo.triangular 3) e).1
    have m : ¬ Badge G (r 4) := fun t => no (swap_bump (t.pair
      (row.edge geo.triangular 3).symm d).1)
    have cost : net G h (r 2) =
        -(rate (G.degree (r 0) = 5) (G.degree (r 4) = 5) (Badge G (r 1)) (Badge G (r 3))
          (Tag G (r 1)) (Tag G (r 3)) : ℤ) :=
      (depart geo dh (row.add 2) ok.still.quiet c b d (.inr e)).2.2
    have cost' : net G h (r 5) =
        -(rate (G.degree (r 3) = 5) (G.degree (r 0) = 5) (Badge G (r 4)) (Badge G (r 6))
          (Tag G (r 4)) (Tag G (r 6)) : ℤ) :=
      (depart geo dh (row.add 5) ok.still.quiet f e g (.inl d)).2.2
    have more : net G h (r 2) = -2 := by simpa [rate, a, e, n] using cost
    have more' : net G h (r 5) = -2 := by simpa [rate, d, a, m] using cost'
    have := parcel_le (G := G) (h := r 0) (x := r 6) (y := r 1)
    omega
  omega

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
