import MettapediaFourColor.StraightPoleBeforeLast

/-!
# A private pentagon needs a free hexagon on the rim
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

def largeRim (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  (G.neighborFinset a).filter (fun v => 7 ≤ G.degree v)

def freeHex (G : SimpleGraph W) [G.LocallyFinite] (v t : W) :=
  G.degree v = 6 ∧ ¬LastSite G v t

variable (h : StripRules R)
include geo h

theorem private_slot (high : 7 ≤ G.degree a) (l : Corner R a z t)
    (m : Corner R a t c) (r : Corner R a c u) (ne : z ≠ c) (p : privateFive G t) :
    freeHex G z t ∨ freeHex G c u := by
  have zt := (Corner.rotate _ geo.triangular l).1
  have tc := (Corner.rotate _ geo.triangular m).1
  have small {v} (e : G.Adj t v) (av : G.Adj a v) : G.degree v ≤ 6 :=
    le_of_not_gt fun hv => p.2 ⟨_,_,av.ne,l.2.1.symm,high,e,hv⟩
  have dz := small zt.symm l.1
  have dc := small tc m.2.1
  have := geo.minimum_degree c
  have := geo.minimum_degree z
  by_cases f : G.degree z = 5
  · have g : G.degree c ≠ 5 := fun d =>
      p.2 (h.guard high l.1 m.1 m.2.1 zt.symm tc ne f (p.1.trans_le (by decide)) d)
    exact .inr ⟨by omega,fun last => before_last geo h.toLastRules high m r last p.1⟩
  left
  refine ⟨by omega,?_⟩
  rintro ⟨w,b,zw,_⟩
  exact p.2 (bare_forces_joint geo h.toLastRules b p.1 ⟨a,m.1.symm,high⟩ zw zt)

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
