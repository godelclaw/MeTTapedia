import MettapediaFourColor.StraightPolePrivateBill

/-!
# When a last visit is two positions before a pentagon
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

namespace Incidence

open ExceptionalCoreCollision BentStrip

variable (h : StripRules R)
include geo h

/-- Only the intermediate site needs to be free of other large neighbours. -/
theorem last_turn (high : 7 ≤ G.degree a) (mark : LastSite G z t)
    (step : Corner R a z t) (next : Corner R a t u)
    (free : ¬JointAt G t) (low : G.degree t ≤ 6) (du : G.degree u = 5) : False := by
  obtain ⟨p,hp,zp,tp⟩ := mark
  have dt : G.degree t = 6 := by
    have := geo.minimum_degree t
    by_contra v
    exact free (bare_forces_joint geo h.toLastRules hp (by omega) ⟨_,next.1.symm,high⟩
      zp (Corner.rotate _ geo.triangular step).1)
  have dz := bare_hex geo h.cov hp.1 hp.2 zp.symm
  obtain ⟨y,q,x,c,row⟩ := read_six geo dz (Corner.rotate _ geo.triangular step)
  have shift : (fun i : Fin 6 => (![a,t,y,q,x,c] : Fin 6 → W) (i+3)) = ![q,x,c,a,t,y] := by
    funext i; fin_cases i <;> rfl
  have br := row.add 3
  rw [shift] at br
  have off : ¬G.Adj a p := fun l => hp.2 ⟨_,l.symm,high⟩
  have ne : a ≠ p := by have := hp.1; intro eq; rw [eq] at high; omega
  obtain ⟨i,hi⟩ := row.covers zp
  fin_cases i
  · exact ne hi
  · change t = p at hi
    exact off (hi ▸ (row.edge geo.triangular 0 : G.Adj a t))
  · change y = p at hi
    exact tp (hi ▸ (row.edge geo.triangular 1 : G.Adj t y))
  · change q = p at hi
    subst q
    have dy := bare_hex geo h.cov hp.1 hp.2 (row.edge geo.triangular 2 : G.Adj y p).symm
    exact hook_turn_free geo h.forward free high hp br dz dy dt du step next
  · change x = p at hi
    subst x
    have dq := bare_hex geo h.cov hp.1 hp.2 (row.edge geo.triangular 3 : G.Adj q p).symm
    have dy : G.degree y = 6 := by
      have small : G.degree y ≤ 6 := low_at free high next.1.symm (row.edge geo.triangular 1)
        (row.dist.ne (show (0 : Fin 6) ≠ 2 by decide))
      have := geo.minimum_degree y
      by_contra v
      exact h.stop hp (show G.degree y = 5 by omega) (row.dist.ne (show (4 : Fin 6) ≠ 2 by decide))
        zp.symm (row.edge geo.triangular 3).symm (row.spoke 3) (row.spoke 2)
        (row.edge geo.triangular 2).symm
    have := (strip_branch geo h.short h.tip h.turn free (du.trans_le (by decide)) high hp
        br dq dz dy dt step next).1
    omega
  change c = p at hi
  exact off (hi ▸ (row.edge geo.triangular 5 : G.Adj c a).symm)

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
