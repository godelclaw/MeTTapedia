import MettapediaFourColor.StraightPoleSubsetBound

/-!
# Clear five positions by looking only at contested hexagons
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

/-- End accounting needs no bound on consecutive pentagons. -/
def quietRim (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  ¬Touch G a ∧ ∀ t, G.Adj a t → ¬contested G a t

variable (h : StripRules R)
include geo h

theorem clear_zone (high : 7 ≤ G.degree a) (safe : quietRim G a) (mark : LastSite G z t)
    (prev : Corner R a b c) (step : Corner R a c z)
    (next : Corner R a z t) (last : Corner R a t u) :
    G.degree b ≠ 5 ∧ G.degree c ≠ 5 ∧ G.degree z ≠ 5 ∧ G.degree t ≠ 5 ∧ G.degree u ≠ 5 := by
  obtain ⟨p,hp,zp,tp⟩ := mark
  have cz := (Corner.rotate _ geo.triangular step).1
  have zt := (Corner.rotate _ geo.triangular next).1
  have dz := bare_hex geo h.cov hp.1 hp.2 zp.symm
  have side {v} (av : G.Adj a v) (zv : G.Adj z v) : G.degree v = 6 := by
    have := geo.minimum_degree v
    have low : G.degree v ≤ 6 := le_of_not_gt fun l => safe.1 ⟨_,av,l⟩
    by_contra n
    have f : G.degree v = 5 := by omega
    have j := (joint_flanks geo h.toLastRules hp f ⟨_,av.symm,high⟩ zp zv).2
    exact safe.2 z next.1 ⟨⟨dz,j,_,av,zv,f⟩,.inr ⟨p,hp,.inl zp⟩⟩
  have dc := side step.1 cz.symm
  have dt := side last.1 zt
  have free {v w} (av : G.Adj a v) (zv : G.Adj z v) (aw : G.Adj a w)
      (vw : G.Adj v w) (fw : G.degree w = 5) : ¬JointAt G v := fun j =>
    safe.2 v av ⟨⟨side av zv,j,w,aw,vw,fw⟩,.inr ⟨p,hp,.inr ⟨z,next.1,zv.symm,zp⟩⟩⟩
  refine ⟨?_,by omega,by omega,by omega,?_⟩
  · intro db
    have bc := (Corner.rotate _ geo.triangular prev).1
    have f := free step.1 cz.symm prev.1 bc.symm db
    by_cases cp : G.Adj c p
    · exact f (joint_flanks geo h.toLastRules hp db ⟨_,prev.1.symm,high⟩ cp bc.symm).2
    exact hook_side_at (Plate.reflect_geo geo) h.reverse h.cov f high hp zp tp cp dc
      (Plate.reflect_corner.mpr next) (Plate.reflect_corner.mpr step)
      (Plate.reflect_corner.mpr prev) db
  intro du
  have f := free last.1 zt last.2.1 (Corner.rotate _ geo.triangular last).1 du
  exact last_turn geo h high ⟨_,hp,zp,tp⟩ next last f dt.le du

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
