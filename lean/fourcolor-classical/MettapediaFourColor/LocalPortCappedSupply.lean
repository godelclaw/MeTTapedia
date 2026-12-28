import MettapediaFourColor.LocalPortCappedAssemble

/-!
# All seven stars follow from a pentagon and one opposite tip
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Capped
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
  (geo : WheelGeometricDomain.Data R) {p a b c d e q u : W}

include geo in
theorem supply {v : Fin 5 → W} (pent : G.degree p = 5) (row : RimAt R p v)
    (hex : ∀ i, G.degree (v i) = 6) (dq : G.degree q = 5) (ne : p ≠ q)
    (ha : G.Adj (v 0) q) (hb : G.Adj (v 1) q) :
    ∃ z : Fin 17 → W, Chart frame R z ∧ z 0 = p ∧ ∀ i, ∃ c, z (frame.base c) = v i := by
  obtain ⟨l,edge,l0,l6,l7⟩ := Tandem.rows geo pent row (hex 0) (hex 1) dq ne ha hb
  have eq : l = ![v 4,l 1,l 2,l 3,l 4,l 5,v 2,v 3] := by
    funext j
    fin_cases j <;> first | rfl | assumption
  rw [eq] at edge
  obtain ⟨f,i,c⟩ := extend geo (hex 2) (row.order 1) (row.order 2)
    (show Corner R (v 1) (v 2) (l 5) from edge.mate.order 4)
  obtain ⟨j,k,d⟩ := extend geo (hex 3) (row.order 2) (row.order 3)
    (show Corner R (v 2) (v 3) i from c.order 4)
  obtain ⟨x,y,e⟩ := extend geo (hex 4) (row.order 3) (row.order 4)
    (show Corner R (v 3) (v 4) k from d.order 4)
  have last : y = l 1 := corner_left_unique (Corner.rotate _ geo.triangular
    (show Corner R (v 4) (v 0) y from e.order 4))
    (show Corner R (v 0) (l 1) (v 4) from edge.hub.order 3)
  subst y
  refine ⟨_,assemble edge c d e pent dq (hex 0) (hex 1) (hex 2) (hex 3) (hex 4),rfl,?_⟩
  intro t
  exact ⟨(t.natAdd 2 : Fin 7),by fin_cases t <;> rfl⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Capped
