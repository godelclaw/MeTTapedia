import MettapediaFourColor.StraightPoleFundedGain

/-!
# Two pentagons of a triple must be shared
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

open ExceptionalCoreCollision

include geo in
/-- At a middle pentagon there are only two places left after accounting
for the hub and the two other pentagons. Each is next to an end. -/
theorem triple_end (high : 7 ≤ G.degree a) (l : Corner R a z t)
    (r : Corner R a t u) (dz : G.degree z = 5) (dt : G.degree t = 5)
    (du : G.degree u = 5) (j : JointAt G t) : JointAt G z ∨ JointAt G u := by
  obtain ⟨s,row,s0,s1⟩ := RimAt.start geo dt (Corner.rotate _ geo.triangular r)
  have s4 : s 4 = z := corner_right_unique (show Corner R t (s 0) (s 4) from row.order 4)
    (by rw [s0]; exact Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular l))
  obtain ⟨b,c,ne,tb,hb,tc,hc⟩ := j
  obtain ⟨w,tw,hw,diff⟩ : ∃ w, G.Adj t w ∧ 7 ≤ G.degree w ∧ a ≠ w := by
    by_cases v : a = b
    · exact ⟨_,tc,hc,v.symm ▸ ne⟩
    exact ⟨_,tb,hb,v⟩
  subst a u z
  obtain ⟨i,rfl⟩ := row.covers tw
  fin_cases i
  · exact (diff rfl).elim
  · change 7 ≤ G.degree (s 1) at hw
    omega
  · exact .inr ⟨_,_,diff,r.2.1.symm,high,row.edge geo.triangular 1,hw⟩
  · exact .inl ⟨_,_,diff,l.1.symm,high,(row.edge geo.triangular 3).symm,hw⟩
  change 7 ≤ G.degree (s 4) at hw
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
