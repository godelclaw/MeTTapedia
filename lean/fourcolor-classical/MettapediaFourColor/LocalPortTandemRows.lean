import MettapediaFourColor.LocalPortTandemRepair
import MettapediaFourColor.LocalPortBridgeRows

/-!
# A shared side determines the order of its two hexagons
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open Plate SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment PlanarCuts
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b t d c r u : W}

include geo in
theorem rows {v : Fin 5 → W} (pent : G.degree p = 5) (row : RimAt R p v)
    (da : G.degree (v 0) = 6) (db : G.degree (v 1) = 6) (dt : G.degree t = 5)
    (ne : p ≠ t) (ha : G.Adj (v 0) t) (hb : G.Adj (v 1) t) :
    ∃ z, Bridge.Rows R (v 0) (v 1) t p z ∧ z 0 = v 4 ∧ z 6 = v 2 ∧ z 7 = v 3 := by
  have ab : Corner R (v 0) p (v 1) :=
    Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (row.order 0))
  have side : Corner R (v 0) (v 1) t := by
    rcases geo.triangle_facial _ _ _ ab.2.1 hb ha.symm with f|f
    · exact f
    exact (ne (corner_left_unique ab f)).elim
  obtain ⟨s,m,s0,s1⟩ := RimAt.start geo da side
  have s2 : s 2 = p := by
    have e : Corner R (v 0) (s 2) (s 1) := m.order 1
    rw [s1] at e
    exact corner_left_unique e ab
  obtain ⟨z,k⟩ := Bridge.glue geo m (s0.symm ▸ dt) (s1.symm ▸ db) (s2.symm ▸ pent)
  rw [s0,s1,s2] at k
  have z6 : z 6 = v 2 := corner_left_unique
    (show Corner R p (z 6) (v 1) from k.bottom.order 1) (row.order 1)
  have z7 : z 7 = v 3 := by
    have e : Corner R p (z 7) (z 6) := k.bottom.order 2
    rw [z6] at e
    exact corner_left_unique e (row.order 2)
  exact ⟨z,k,Plate.distinct_next R (show Corner R p (v 0) (z 0) from k.bottom.order 4)
    (row.order 4),z6,z7⟩

omit [Finite W] in
include geo in
theorem common {l s : Fin 8 → W} (left : Bridge.Rows R a b t p l)
    (right : Bridge.Rows R c d r p s) (i : l 6 = c) (j : s 0 = b) : s 1 = l 5 := by
  have u : Corner R b (l 6) (l 5) := left.mate.order 4
  have v : Corner R c (s 1) (s 0) := right.hub.order 3
  rw [i] at u
  rw [j] at v
  exact corner_left_unique v (Corner.rotate _ geo.triangular u)

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
