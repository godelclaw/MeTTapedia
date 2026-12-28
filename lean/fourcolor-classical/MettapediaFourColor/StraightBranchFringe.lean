import MettapediaFourColor.StraightBranchPair
import MettapediaFourColor.LocalPortJunctionFringeRows

/-!
# There is room on the near side of a branch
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

def Found (P : Plate) (R : Data G) : Prop := ∃ z, Chart P R z

variable {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)

omit [Fintype W] [G.LocallyFinite] in
theorem display (rr : RimAt R h r) : RimAt R h ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] :=
  (show r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] from by funext i; fin_cases i <;> rfl) ▸ rr

include geo dh row
set_option maxHeartbeats 1200000 in
-- Glue the three sevens using their oriented triangular corners.
theorem fringe (ok : Shape G) (dp : G.degree (r 0) = 5)
    (dq : G.degree (r 1) = 5) (hit : Attached G (r 0) (r 1))
    (dd : G.degree (r 5) = 5) : Found Fringe.frame R := by
  obtain ⟨i, j, z, w, k, l, rp, rq, rz, rw, dz, dw, de, di, _, _⟩ :=
    rows geo ok dh dp dq hit (row.order 6) (row.order 0) (row.order 1)
  obtain ⟨j0, m, rd⟩ := spoke geo dd (row.order 4) (row.order 5)
  obtain ⟨n, o, re⟩ := Junction.bridge geo de rd rp
  obtain ⟨l1, k', ri⟩ := joinSeven geo di
    (Corner.rotate _ geo.triangular (rp.order 1))
    (Corner.rotate _ geo.triangular (re.order 4))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (rz.order 1)))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (rp.order 2)))
  have eq : k' = k := distinct_next R (ri.order 4)
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (rw.order 1)))
  subst k'
  exact ⟨_, Fringe.assemble (display row) rq rp rz rw re ri rd dh dq dp dz dw de di dd⟩

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
