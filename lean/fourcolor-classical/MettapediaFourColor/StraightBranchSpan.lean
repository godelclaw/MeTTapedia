import MettapediaFourColor.StraightBranchFringe
import MettapediaFourColor.LocalPortJunctionWideSpanRows

/-!
# The opposite end of the seven also leaves room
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

omit [Fintype W] [G.LocallyFinite] in
theorem shift (rr : RimAt R h ![a, b, c, d, e, i, j]) :
    RimAt R h ![j, a, b, c, d, e, i] := by
  have eq : (fun t : Fin 7 => (![a, b, c, d, e, i, j] : Fin 7 → W) (t + 6)) =
      ![j, a, b, c, d, e, i] := by funext t; fin_cases t <;> rfl
  rw [← eq]
  exact rr.add 6

include geo dh row
set_option maxHeartbeats 1800000 in
-- Read the two gaps in sequence, sharing the corner between them.
theorem span (ok : Shape G) (dp : G.degree (r 0) = 5)
    (dq : G.degree (r 1) = 5) (hit : Attached G (r 0) (r 1))
    (db : G.degree (r 3) = 7) (dc : G.degree (r 4) = 5)
    (arm : Bump G (r 4) (r 3)) : Found WideSpan.frame R := by
  obtain ⟨i, j, z, w, k, l, rp, rq, rz, rw, dz, dw, _, _, dj, da⟩ :=
    rows geo ok dh dp dq hit (row.order 6) (row.order 0) (row.order 1)
  obtain ⟨t, j0, rc⟩ := spoke geo dc (row.order 3) (row.order 4)
  have dt := atLeft geo dh rc arm
  obtain ⟨m, n, jr⟩ := joinSeven geo dj
    (Corner.rotate _ geo.triangular (rz.order 2))
    (Corner.rotate _ geo.triangular (rw.order 3))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (rq.order 3)))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (rz.order 3)))
  have rj := shift jr
  obtain ⟨o, v, ar⟩ := joinSeven geo da
    (Corner.rotate _ geo.triangular (rq.order 3))
    (Corner.rotate _ geo.triangular (rj.order 5))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (row.order 2)))
    (Corner.rotate _ geo.triangular (row.order 1))
  have ra := shift ar
  obtain ⟨x, y, rb⟩ := joinSeven geo db
    (Corner.rotate _ geo.triangular (row.order 2))
    (Corner.rotate _ geo.triangular (ra.order 5))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (rc.order 1)))
    (Corner.rotate _ geo.triangular (rc.order 0))
  obtain ⟨e0, rt⟩ := onLeft geo dt rc (rb.order 4)
  exact ⟨_, WideSpan.assemble (display row) rp rq rc rz rt rw rj ra rb
    dh dp dq dc dz dt dw dj da db⟩

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
