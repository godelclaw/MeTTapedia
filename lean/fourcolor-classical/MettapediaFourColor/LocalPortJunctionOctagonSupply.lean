import MettapediaFourColor.LocalPortJunctionOctagonRows

/-!
# Choosing the shared seven on either side

The two flanks next to the singleton are the only ones which
matter for choosing an orientation. Reflection transports the
rows and the outside colouring together.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p h : W}

theorem backRow {n : ℕ} [NeZero n] {r : Fin n → W} (s : RimAt R h r) (k : Fin n) :
    RimAt (reflect R) h (fun i => r (k-i)) := by
  constructor
  · intro i j m
    exact sub_right_inj.mp (s.dist m)
  · intro w e
    obtain ⟨i, rfl⟩ := s.covers e
    exact ⟨k-i, by rw [sub_sub_cancel]⟩
  intro i
  apply reflect_corner.mpr
  have t := s.order (k-(i+1))
  rwa [show k-(i+1)+1 = k-i by abel] at t

theorem Middle.back (m : Middle R h p) : Middle (reflect R) h p := by
  refine ⟨m.1, ?_⟩
  intro r row e
  have s : RimAt R p (fun i => r (0-i)) := backRow row 0
  obtain ⟨a, b, c, d⟩ := m.2 _ s e
  exact ⟨d, c, b, a⟩

theorem Flank.back (m : Flank R h p) : Flank (reflect R) h p := by
  refine ⟨m.1, ?_⟩
  intro r row e
  have s : RimAt R p (fun i => r (0-i)) := backRow row 0
  exact (m.2 _ s e).symm

namespace Octagon

def Found (R : Data G) (h : W) : Prop :=
  ∃ z, Chart frame R z ∧ z (frame.base (0 : Fin 10)) = h

variable [Finite W] (dh : G.degree h = 8) {r : Fin 8 → W} (row : RimAt R h r)
  (mid : Middle R h (r 6)) (dc : G.degree (r 2) ≠ 5)

include geo dh row mid dc

set_option maxHeartbeats 1300000 in
-- Instantiate all ten rows on the same stars.
omit mid in
theorem singleTip {i j : W} (rw : RimAt R (r 6) ![h, r 5, i, j, r 7])
    (dw : G.degree (r 6) = 5) (di : G.degree i = 5)
    (dd : G.degree (r 7) ≠ 5) (da : G.degree (r 5) = 7)
    (pq : Flank R h (r 0) ∨ Flank R h (r 1)) (uv : Flank R h (r 3) ∨ Flank R h (r 4)) :
    Found R h := by
  obtain ⟨l, r₂, t, rp, rq, dp, dq, dt⟩ :=
    endRows geo pq dd dc (row.order 7) (row.order 0) (row.order 1)
  obtain ⟨y, z, s, ru, rv, du, dv, ds⟩ :=
    endRows geo uv dc (show G.degree (r 5) ≠ 5 by omega) (row.order 2) (row.order 3) (row.order 4)
  obtain ⟨n, o, ra⟩ := bridge geo da rv rw
  obtain ⟨x, rt⟩ := onRight geo dt rp (rq.order 2)
  obtain ⟨m, rs⟩ := onRight geo ds ru (rv.order 2)
  obtain ⟨b, ri⟩ := onLeft geo di rw (ra.order 4)
  have e : r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7] := by funext l; fin_cases l <;> rfl
  have rh : RimAt R h ![r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7] := e ▸ row
  exact ⟨_, assemble rh rp rq ru rv rw rt rs ri ra dh dp dq du dv dw dt ds di da, rfl⟩

theorem supply (da : G.degree (r 5) = 7)
    (pq : Flank R h (r 0) ∨ Flank R h (r 1)) (uv : Flank R h (r 3) ∨ Flank R h (r 4)) :
    Found R h := by
  obtain ⟨i, j, rw, _, di, _, dd⟩ := middleRow geo mid (row.order 5) (row.order 6)
  exact singleTip geo dh row dc rw mid.1 di dd da pq uv

theorem either (near : G.degree (r 5) = 7 ∨ G.degree (r 7) = 7)
    (pq : Flank R h (r 0) ∨ Flank R h (r 1)) (uv : Flank R h (r 3) ∨ Flank R h (r 4)) :
    Found R h ∨ Found (reflect R) h := by
  rcases near with a | d
  · exact .inl (supply geo dh row mid dc a pq uv)
  exact .inr (supply (reflect_geo geo) dh (backRow row 4) mid.back dc d
    (uv.symm.imp Flank.back Flank.back) (pq.symm.imp Flank.back Flank.back))

end Octagon
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
