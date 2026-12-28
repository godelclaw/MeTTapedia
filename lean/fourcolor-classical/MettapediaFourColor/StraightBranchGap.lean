import MettapediaFourColor.StraightBranchCrossing

/-!
# Read the net charge at each position of a heptagon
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

def net (G : SimpleGraph W) [G.LocallyFinite] (h p : W) : ℤ :=
  (bill G p h : ℤ) + post G p h - post G h p

def parcel (G : SimpleGraph W) [G.LocallyFinite] (h x y : W) :=
  rate (Aim G x h) (Aim G y h) (Badge G x) (Badge G y) (Tag G x) (Tag G y)

theorem net_basic (dp : G.degree p = 5) : net G h p = bill G p h := by
  simp [net, post, dp]

theorem parcel_le : parcel G h x y ≤ 4 := rate_max _ _ _ _ _ _

theorem parcel_clear (off : ¬ Aim G x h) (back : ¬ Aim G y h) : parcel G h x y = 0 := by
  simp [parcel, rate, off, back]

theorem parcel_full (three : 2 < parcel G h x y) :
    Aim G x h ∧ Aim G y h ∧ ¬ Tag G x ∧ ¬ Tag G y := by
  unfold parcel rate at three
  split_ifs at three <;> first | contradiction | tauto

theorem parcel_single (b : Badge G x) (off : ¬ Aim G y h) : parcel G h x y ≤ 1 := by
  by_cases f : Aim G x h <;> simp [parcel, rate, b, off, f]

theorem parcel_swap : parcel G h x y = parcel G h y x := rate_swap _ _ _ _ _ _

variable [Finite W]
include geo

theorem cross_edge (dh : G.degree h = 7) (dg : G.degree g ≠ 5)
    (hg : G.Adj h g) (hx : G.Adj h x) (gx : G.Adj g x)
    (hy : G.Adj h y) (gy : G.Adj g y) (ne : x ≠ y)
    (dx : G.degree x = 5) (dy : G.degree y = 5) :
    net G h g = (parcel G g x y : ℤ) - parcel G h x y := by
  unfold net
  rw [edge_post geo hg hx gx hy gy ne, edge_post geo hg.symm gx hx gy hy ne]
  by_cases e : G.degree g = 7
  · simp [bill, dh, e, gift, dx, dy, parcel, Aim]
  simp [bill, dh, dg, e, gift, dx, dy, parcel, Aim, rate]

variable {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
include dh row

theorem on_five (p : G.degree (r 0) = 5) :
    net G h (r 0) = 2 + (arm G (r 6) : ℤ) + arm G (r 1) +
      (if G.degree (r 6) = 5 ∨ G.degree (r 1) = 5 then 0 else (bonus G (r 0) : ℤ)) := by
  rw [net_basic p, price geo (row.spoke 0).symm (row.edge geo.triangular 6).symm (row.spoke 6)
    (row.edge geo.triangular 0) (row.spoke 1) (row.dist.ne (by decide)) p dh]
  push_cast
  rfl

omit dh in
theorem at_space (b : G.degree (r 0) ≠ 5) (off : G.degree (r 6) ≠ 5 ∨ G.degree (r 1) ≠ 5) :
    net G h (r 0) = 0 := by
  have e := row.spoke 0
  have l := row.spoke 6
  have t := row.spoke 1
  have r0 := row.edge geo.triangular 0
  have r6 := (row.edge geo.triangular 6).symm
  have ne := row.dist.ne (by decide : (6 : Fin 7) ≠ 1)
  unfold net
  rw [edge_post geo e l r6 t r0 ne, edge_post geo e.symm r6 l r0 t ne]
  rcases off with n | n <;> simp [bill, b, gift, n]

theorem land (b : G.degree (r 0) ≠ 5) (x : G.degree (r 6) = 5)
    (y : G.degree (r 1) = 5) :
    net G h (r 0) = (parcel G (r 0) (r 6) (r 1) : ℤ) - parcel G h (r 6) (r 1) :=
  cross_edge geo dh b (row.spoke 0) (row.spoke 6) (row.edge geo.triangular 6).symm
    (row.spoke 1) (row.edge geo.triangular 0) (row.dist.ne (by decide)) x y

theorem depart (quiet : QuietWings G) (b : G.degree (r 0) ≠ 5)
    (x : G.degree (r 6) = 5) (y : G.degree (r 1) = 5)
    (on : G.degree (r 5) = 5 ∨ G.degree (r 2) = 5) :
    ¬ Aim G (r 6) (r 0) ∧ ¬ Aim G (r 1) (r 0) ∧
    net G h (r 0) =
      -(rate (G.degree (r 5) = 5) (G.degree (r 2) = 5) (Badge G (r 6)) (Badge G (r 1))
        (Tag G (r 6)) (Tag G (r 1)) : ℤ) := by
  have xh : Aim G (r 6) h ↔ G.degree (r 5) = 5 := by
    have m := (flaps geo (row.spoke 6).symm (row.edge geo.triangular 5).symm (row.spoke 5)
      (row.edge geo.triangular 6) (row.spoke 0) (row.dist.ne (by decide))).1
    change Bump G (r 6) h ↔ G.degree (r 5) = 5 ∨ G.degree (r 0) = 5 at m
    simp only [Aim, dh, m, b, or_false, true_and]
  have yh : Aim G (r 1) h ↔ G.degree (r 2) = 5 := by
    have m := (flaps geo (row.spoke 1).symm (row.edge geo.triangular 1) (row.spoke 2)
      (row.edge geo.triangular 0).symm (row.spoke 0) (row.dist.ne (by decide))).1
    change Bump G (r 1) h ↔ G.degree (r 2) = 5 ∨ G.degree (r 0) = 5 at m
    simp only [Aim, dh, m, b, or_false, true_and]
  obtain ⟨u, v⟩ := no_counter geo quiet (row.spoke 0) (row.spoke 6)
    (row.edge geo.triangular 6).symm (row.spoke 1) (row.edge geo.triangular 0)
    (row.dist.ne (by decide)) x y (on.imp xh.mpr yh.mpr)
  refine ⟨u, v, ?_⟩
  rw [land geo dh row b x y, parcel_clear u v]
  simp only [parcel, xh, yh, Nat.cast_zero, zero_sub]

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
