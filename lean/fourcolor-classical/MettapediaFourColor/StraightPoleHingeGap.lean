import MettapediaFourColor.StraightPoleHingeCrossing

/-!
# Accounting on a seven with its true two-sided gaps

A positive slot adds to the load at the central vertex. A negative
slot sends part of the load to the vertex across the gap.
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

def slot (G : SimpleGraph W) [G.LocallyFinite] (h p : W) : ℤ :=
  (invoice G p h : ℤ) + send G p h - send G h p

def Aim (G : SimpleGraph W) [G.LocallyFinite] (p h : W) :=
  G.degree h = 7 ∧ Bump G p h

def cargo (G : SimpleGraph W) [G.LocallyFinite] (h x y : W) :=
  toll (Aim G x h) (Aim G y h) (Badge G x) (Badge G y)

theorem basic (dp : G.degree p = 5) : slot G h p = invoice G p h := by
  simp [slot, send, dp]

theorem cargo_le : cargo G h x y ≤ 3 := toll_max _ _ _ _

theorem cargo_clear (off : ¬ Aim G x h) (back : ¬ Aim G y h) : cargo G h x y = 0 := by
  simp [cargo, toll, off, back]

theorem cargo_full (three : 2 < cargo G h x y) :
    Aim G x h ∧ Aim G y h ∧ ¬ Badge G x ∧ ¬ Badge G y := by
  unfold cargo toll at three
  split_ifs at three <;> first | contradiction | tauto

theorem cargo_single (b : Badge G x) (off : ¬ Aim G y h) : cargo G h x y ≤ 1 := by
  by_cases f : Aim G x h <;> simp [cargo, toll, b, off, f]

theorem cargo_swap : cargo G h x y = cargo G h y x := toll_swap _ _ _ _

variable [Finite W]
include geo

theorem at_gap (dh : G.degree h = 7) (dg : G.degree g ≠ 5)
    (hg : G.Adj h g) (hx : G.Adj h x) (gx : G.Adj g x)
    (hy : G.Adj h y) (gy : G.Adj g y) (ne : x ≠ y)
    (dx : G.degree x = 5) (dy : G.degree y = 5) :
    slot G h g = (cargo G g x y : ℤ) - cargo G h x y := by
  unfold slot
  rw [edge_send geo hg hx gx hy gy ne, edge_send geo hg.symm gx hx gy hy ne]
  by_cases e : G.degree g = 7
  · simp [invoice, dh, e, offer, dx, dy, cargo, Aim]
  simp [invoice, dh, dg, e, offer, dx, dy, cargo, Aim, toll]

theorem no_counter (quiet : QuietWings G) (hg : G.Adj h g)
    (hx : G.Adj h x) (gx : G.Adj g x) (hy : G.Adj h y) (gy : G.Adj g y)
    (ne : x ≠ y) (dx : G.degree x = 5) (dy : G.degree y = 5)
    (l : Aim G x h ∨ Aim G y h) : ¬ Aim G x g ∧ ¬ Aim G y g := by
  let _ := Fintype.ofFinite W
  have move (dg : G.degree g = 7) : Push G h g := by
    rcases l with ⟨dh, t, xt, ht, dt⟩ | ⟨dh, t, yt, ht, dt⟩
    · exact ⟨dh, by omega, hg, x, y, t, hx, gx, hy, gy, ne, ht, xt, dx, dy, dt⟩
    exact ⟨dh, by omega, hg, y, x, t, hy, gy, hx, gx, ne.symm, ht, yt, dy, dx, dt⟩
  constructor
  · rintro ⟨dg, t, xt, gt, dt⟩
    exact (arrival geo quiet (move dg) dg hx gx).2 _ xt gt dt
  rintro ⟨dg, t, yt, gt, dt⟩
  exact (arrival geo quiet (move dg) dg hy gy).2 _ yt gt dt

variable {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
include dh row

theorem occupied (p : G.degree (r 0) = 5) :
    slot G h (r 0) = 2 + (arm G (r 6) : ℤ) + arm G (r 1) +
      (if G.degree (r 6) = 5 ∨ G.degree (r 1) = 5 then 0 else (extra G (r 0) : ℤ)) := by
  rw [basic p, fee geo (row.spoke 0).symm (row.edge geo.triangular 6).symm (row.spoke 6)
    (row.edge geo.triangular 0) (row.spoke 1) (row.dist.ne (by decide)) p dh]
  push_cast
  rfl

omit dh in
theorem space (b : G.degree (r 0) ≠ 5) (off : G.degree (r 6) ≠ 5 ∨ G.degree (r 1) ≠ 5) :
    slot G h (r 0) = 0 := by
  have e := row.spoke 0
  have l := row.spoke 6
  have t := row.spoke 1
  have r0 := row.edge geo.triangular 0
  have r6 := (row.edge geo.triangular 6).symm
  have ne := row.dist.ne (by decide : (6 : Fin 7) ≠ 1)
  unfold slot
  rw [edge_send geo e l r6 t r0 ne, edge_send geo e.symm r6 l r0 t ne]
  rcases off with n | n <;> simp [invoice, b, offer, n]

theorem landing (b : G.degree (r 0) ≠ 5) (x : G.degree (r 6) = 5)
    (y : G.degree (r 1) = 5) :
    slot G h (r 0) = (cargo G (r 0) (r 6) (r 1) : ℤ) - cargo G h (r 6) (r 1) :=
  at_gap geo dh b (row.spoke 0) (row.spoke 6) (row.edge geo.triangular 6).symm
    (row.spoke 1) (row.edge geo.triangular 0) (row.dist.ne (by decide)) x y

theorem outgoing (quiet : QuietWings G) (b : G.degree (r 0) ≠ 5)
    (x : G.degree (r 6) = 5) (y : G.degree (r 1) = 5)
    (on : G.degree (r 5) = 5 ∨ G.degree (r 2) = 5) :
    ¬ Aim G (r 6) (r 0) ∧ ¬ Aim G (r 1) (r 0) ∧
    slot G h (r 0) =
      -(toll (G.degree (r 5) = 5) (G.degree (r 2) = 5) (Badge G (r 6)) (Badge G (r 1)) : ℤ) := by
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
  rw [landing geo dh row b x y, cargo_clear u v]
  simp only [cargo, xh, yh, Nat.cast_zero, zero_sub]

end
end FourColor.Augment.Local.Straight.Surround.Hinge
