import MettapediaFourColor.StraightPoleSharedPayment

/-!
# A last visit always has a nonpentagonal predecessor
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

open ExceptionalCoreCollision Port.Dual.Moment Fin.NatCast

namespace Incidence

variable (h : LastRules R)
include geo h

/-- At the last contact, the bare pentagon cannot be on the side
of the successor. Either of its two possible positions excludes
a pentagon at the predecessor. -/
theorem before_last (high : 7 ≤ G.degree a) (prev : Corner R a c z)
    (step : Corner R a z t) (l : LastSite G z t) : G.degree c ≠ 5 := by
  obtain ⟨p,hp,zp,tp⟩ := l
  have dz := bare_hex geo h.cov hp.1 hp.2 zp.symm
  obtain ⟨y,q,x,c',row⟩ := read_six geo dz (Corner.rotate _ geo.triangular step)
  have tail : c' = c := corner_right_unique (show Corner R z a c' from row.order 5)
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular prev))
  subst c'
  have off : ¬G.Adj a p := fun l => hp.2 ⟨_,l.symm,high⟩
  have ne : a ≠ p := by have := hp.1; intro eq; rw [eq] at high; omega
  intro five
  obtain ⟨i,hi⟩ := row.covers zp
  fin_cases i
  · exact ne hi
  · change t = p at hi
    exact off (hi ▸ (row.edge geo.triangular 0 : G.Adj a t))
  · change y = p at hi
    exact tp (hi ▸ (row.edge geo.triangular 1 : G.Adj t y))
  · change q = p at hi
    subst q
    exact h.stop hp five (row.dist.ne (show (3 : Fin 6) ≠ 5 by decide)) zp.symm
      (row.edge geo.triangular 3) (row.spoke 4) (row.spoke 5) (row.edge geo.triangular 4)
  · change x = p at hi
    subst x
    exact (by decide : (6 : ℕ) ≠ 5) ((bare_hex geo h.cov hp.1 hp.2
      (row.edge geo.triangular 4 : G.Adj p c)).symm.trans five)
  change c = p at hi
  exact off (hi ▸ (row.edge geo.triangular 5 : G.Adj c a).symm)

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
