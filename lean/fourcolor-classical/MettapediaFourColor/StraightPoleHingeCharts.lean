import MettapediaFourColor.StraightPoleHingeTips
import MettapediaFourColor.LocalPortJunctionTripodRows
import MettapediaFourColor.StraightPoleLinkedFour

/-!
# A triple cannot face a pair with a pentagonal common neighbour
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

def Triple (R : Data G) (h : W) : Prop :=
  ∃ z, Chart Tripod.frame R z ∧ z (Tripod.frame.base (0 : Fin 7)) = h

/-- An embedded repair requiring at most two successive gaps. -/
def Opening (R : Data G) : Prop :=
  ∃ h, Forward R h ∨ Forward (reflect R) h ∨ OuterTips.Found R h ∨
    (∃ z, Chart Fork.frame R z ∧ z (Fork.frame.base (5 : Fin 9)) = h) ∨ Triple R h

structure Still (R : Data G) : Prop where
  quiet : QuietWings G
  closed : ¬ Opening R
  guards : Guards R

include geo
variable {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
include dh row

omit [Fintype W] in
theorem tripod [Finite W] (u : G.degree (r 0) = 5) (q : G.degree (r 1) = 5)
    (p : G.degree (r 2) = 5) (x : G.degree (r 4) = 5) (y : G.degree (r 5) = 5)
    (pair : Bump G (r 4) (r 5)) : Triple R h := by
  obtain ⟨m, n, ru⟩ := spoke geo u (row.order 6) (row.order 0)
  obtain ⟨n', o, rq⟩ := spoke geo q (row.order 0) (row.order 1)
  obtain ⟨o', b, rp⟩ := spoke geo p (row.order 1) (row.order 2)
  have same : n' = n :=
    corner_left_unique (rq.order 1) (Corner.rotate _ geo.triangular (ru.order 3))
  have next : o' = o :=
    corner_left_unique (rp.order 1) (Corner.rotate _ geo.triangular (rq.order 3))
  subst n' o'
  obtain ⟨j, l, w, rx, ry, dt⟩ :=
    pairRows geo dh x y pair (row.order 3) (row.order 4) (row.order 5)
  obtain ⟨z, rt⟩ := onRight geo dt rx (ry.order 2)
  have rh : RimAt R h ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] :=
    (show r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] from by funext i; fin_cases i <;> rfl) ▸ row
  exact ⟨_, Tripod.assemble rh ru rq rp rx ry rt dh u q p x y dt, rfl⟩

theorem four (f : Still R) (a : G.degree (r 0) = 5) (b : G.degree (r 1) = 5)
    (c : G.degree (r 2) = 5) (d : G.degree (r 3) = 5) : False := by
  exact linked_four geo f.guards (by omega : 6 ≤ G.degree h) dh.le
    (row.spoke 0) (row.spoke 1) (row.spoke 2) (row.spoke 3) a b c d
    (row.edge geo.triangular 0) (row.edge geo.triangular 1) (row.edge geo.triangular 2)
    (row.dist.ne (by decide)) (row.dist.ne (by decide))

theorem arms (f : Still R) (a : G.degree (r 0) = 7) (p : G.degree (r 1) = 5)
    (u : G.degree (r 4) = 5) (g : G.degree (r 5) = 7) (q : G.degree (r 6) = 5) :
    (Bump G (r 4) (r 5) → ¬ Bump G (r 1) (r 0)) ∧
    (Bump G (r 4) (r 5) → ¬ Bump G (r 6) (r 0)) ∧
    (Bump G (r 1) (r 0) → ¬ Bump G (r 6) (r 5)) := by
  refine ⟨fun s l => f.closed ⟨h, .inr (.inr (.inl ?_))⟩,
    fun s k => f.closed ⟨h, .inl ?_⟩, fun l j => f.closed ⟨h, .inr (.inl ?_)⟩⟩
  · exact facing geo dh row a p u g q s l
  · exact forward geo dh row a p u g q s k
  exact forward (reflect_geo geo) dh (backRow row 5) g u p a q l j

end
end FourColor.Augment.Local.Straight.Surround.Hinge
