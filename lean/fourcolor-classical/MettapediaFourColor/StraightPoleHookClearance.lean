import MettapediaFourColor.StraightPoleStripSpace
import MettapediaFourColor.StraightPoleHookSide

/-!
# Five positions free of rim pentagons at a last contact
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

open Port.Dual.Moment ExceptionalCoreCollision BentStrip Fin.NatCast

variable {s e : W}

variable (h : StripRules R) (sep : SoloAt G a)
include geo h sep

theorem hook_adjacent (high : 7 ≤ G.degree a) (hp : BareFive G p) (zp : G.Adj z p)
    (at' : G.Adj a t) (zt : G.Adj z t) : G.degree t ≠ 5 := by
  intro five
  obtain ⟨_,_,ne,l,m,w,v⟩ :=
    bare_forces_joint geo h.toLastRules hp five ⟨_,at'.symm,high⟩ zp zt
  exact ne ((sep high m at'.symm l).symm.trans (sep high v at'.symm w))

theorem hook_clearance (high : 7 ≤ G.degree a) (mark : LastSite G z t)
    (prev : Corner R a b c) (step : Corner R a c z)
    (next : Corner R a z t) (last : Corner R a t e) :
    G.degree b ≠ 5 ∧ G.degree c ≠ 5 ∧ G.degree z ≠ 5 ∧ G.degree t ≠ 5 ∧ G.degree e ≠ 5 := by
  obtain ⟨p,hp,zp,tp⟩ := mark
  by_cases cp : G.Adj c p
  · obtain ⟨l,m,r,s,u,_⟩ :=
      strip_reservation_at geo (h.site geo sep) high ⟨p,hp,cp,zp⟩ prev step next last
    omega
  have side {v} (av : G.Adj a v) (zv : G.Adj z v) : G.degree v = 6 := by
    have := hook_adjacent geo h sep high hp zp av zv
    have := geo.minimum_degree v
    have : G.degree v ≤ 6 := le_of_not_gt fun l => sep.lone geo high ⟨_,av,l⟩
    omega
  have dc := side step.1 (Corner.rotate _ geo.triangular step).1.symm
  have dt := side next.2.1 (Corner.rotate _ geo.triangular next).1
  have dz := bare_hex geo h.cov hp.1 hp.2 zp.symm
  exact ⟨hook_side (Plate.reflect_geo geo) h.reverse h.cov sep high hp zp tp cp dc
            (Plate.reflect_corner.mpr next) (Plate.reflect_corner.mpr step)
            (Plate.reflect_corner.mpr prev),
    by omega,by omega,by omega,hook_side geo h.forward h.cov sep high hp zp cp tp dt step next last⟩

end
end FourColor.Augment.Local.Straight.Surround
