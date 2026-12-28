import MettapediaFourColor.LocalPortTandemAssemble

/-!
# Geometric supply at two separated sides of a pentagon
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

include geo

/-- Only four of the central neighbours are prescribed.
Each selected side sees another pentagon across it. -/
theorem supply {v : Fin 5 → W} (pent : G.degree p = 5) (row : RimAt R p v)
    (da : G.degree (v 0) = 6) (db : G.degree (v 1) = 6)
    (dc : G.degree (v 2) = 6) (dd : G.degree (v 3) = 6)
    (dt : G.degree t = 5) (nt : p ≠ t) (ha : G.Adj (v 0) t) (hb : G.Adj (v 1) t)
    (dr : G.degree r = 5) (nr : p ≠ r) (hc : G.Adj (v 2) r) (hd : G.Adj (v 3) r) :
    ∃ z : Fin 17 → W, Chart frame R z ∧ z 0 = p := by
  obtain ⟨l,a,l0,l6,l7⟩ := rows geo pent row da db dt nt ha hb
  obtain ⟨s,b,s0,s6,s7⟩ := rows geo pent (row.add 2) dc dd dr nr hc hd
  change Bridge.Rows R (v 2) (v 3) r p s at b
  change s 0 = v 1 at s0
  change s 6 = v 4 at s6
  change s 7 = v 0 at s7
  have j := common geo a b l6 s0
  have u : l = ![v 4,l 1,l 2,l 3,l 4,l 5,v 2,v 3] := by
    funext x
    fin_cases x <;> first | rfl | assumption
  have w : s = ![v 1,l 5,s 2,s 3,s 4,s 5,v 4,v 0] := by
    funext x
    fin_cases x <;> first | rfl | assumption
  rw [u] at a
  rw [w] at b
  exact ⟨_,assemble a b pent da db dt dd dc dr,rfl⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
