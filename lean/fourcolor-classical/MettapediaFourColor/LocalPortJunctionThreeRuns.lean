import MettapediaFourColor.LocalPortJunctionMarked

/-!
# Three payments force one of two embedded charts

No degrees beyond the indicated pentagons and sevens are specified.
The final two neighbours of the hub can coincide with other exterior
labels whenever the geometry permits this.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h u v t : W}
include geo

theorem onLeft (dt : G.degree t = 5) (row : RimAt R p ![h, a, t, b, c])
    (side : Corner R a t d) : ∃ x, RimAt R t ![a, d, x, b, p] :=
  tip geo dt (Corner.rotate _ geo.triangular side)
    (Corner.rotate _ geo.triangular (row.order 1))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (row.order 2)))

theorem onRight (dt : G.degree t = 5) (row : RimAt R p ![h, a, b, t, c])
    (side : Corner R c d t) : ∃ x, RimAt R t ![p, b, x, d, c] :=
  tip geo dt (Corner.rotate _ geo.triangular (row.order 2))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (row.order 3)))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular side))

variable {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
  (first : Middle R h (r 1)) (last : Middle R h (r 6))
include dh row first last

set_option maxHeartbeats 1300000 in
-- Instantiate all nine oriented stars with their common boundary.
theorem Fork.supply (da : G.degree (r 0) = 7)
    (flank : Flank R h (r 3) ∨ Flank R h (r 4)) :
    ∃ z, Chart Fork.frame R z ∧ z (Fork.frame.base (5 : Fin 9)) = h := by
  obtain ⟨l, b, rp, _, dl, _, dc⟩ := middleRow geo first (row.order 0) (row.order 1)
  obtain ⟨j, k, rq, dg, _, dk, _⟩ := middleRow geo last (row.order 5) (row.order 6)
  obtain ⟨i, o, ra⟩ := bridge geo da rq rp
  obtain ⟨x, rl⟩ := onLeft geo dl rp (ra.order 4)
  obtain ⟨m, rk⟩ := onRight geo dk rq (ra.order 2)
  obtain ⟨d, f, t, ru, rv, du, dv, dt⟩ :=
    endRows geo flank dc dg (row.order 2) (row.order 3) (row.order 4)
  obtain ⟨e, rt⟩ := onRight geo dt ru (rv.order 2)
  have rh : RimAt R h ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] :=
    (show r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] from by funext i; fin_cases i <;> rfl) ▸ row
  exact ⟨_, Fork.assemble ra rl rp rq rk rh ru rv rt da dl first.1 last.1 dk dh du dv dt, rfl⟩

set_option maxHeartbeats 1500000 in
-- The two intermediate sevens determine both sides of the common pentagon pair.
theorem Arch.supply (da : G.degree (r 0) = 7) (dr : G.degree (r 5) = 7)
    (third : Middle R h (r 4)) :
    ∃ z, Chart Arch.frame R z ∧ z (Arch.frame.base (6 : Fin 10)) = h := by
  obtain ⟨l, b, rp, _, dl, _, _⟩ := middleRow geo first (row.order 0) (row.order 1)
  obtain ⟨j, k, rq, _, dj, dk, _⟩ := middleRow geo last (row.order 5) (row.order 6)
  obtain ⟨e, s, ru, _, _, ds, _⟩ := middleRow geo third (row.order 3) (row.order 4)
  obtain ⟨i, o, ra⟩ := bridge geo da rq rp
  obtain ⟨g, m, rr⟩ := bridge geo dr ru rq
  obtain ⟨x, rl⟩ := onLeft geo dl rp (ra.order 4)
  obtain ⟨n, rk⟩ := onRight geo dk rq (ra.order 2)
  obtain ⟨f, rs⟩ := onRight geo ds ru (rr.order 2)
  obtain ⟨y, rj⟩ := tip geo dj
    (Corner.rotate _ geo.triangular (rq.order 1))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (rq.order 2)))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (rk.order 1)))
  have eq : y = m := corner_left_unique (rj.order 1) (Corner.rotate _ geo.triangular (rr.order 4))
  subst y
  have rh : RimAt R h ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] :=
    (show r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] from by funext i; fin_cases i <;> rfl) ▸ row
  exact ⟨_, Arch.assemble ra rl rp rq rk rj rh ru rr rs
    da dl first.1 last.1 dk dj dh third.1 dr ds, rfl⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
