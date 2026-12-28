import MettapediaFourColor.StraightPoleLastTurn

/-!
# Double claims at a shared rim vertex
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

def clash (G : SimpleGraph W) [G.LocallyFinite] (a t : W) :=
  G.degree t = 6 ∧ JointAt G t ∧ ∃ e, G.Adj a e ∧ G.Adj t e ∧ G.degree e = 5

def hinges (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  (G.neighborFinset a).filter (clash G a)

def carry (G : SimpleGraph W) [G.LocallyFinite] (v w : W) : ℕ :=
  if 7 ≤ G.degree v ∧ G.degree w = 5 then 1 else 0

def claim (G : SimpleGraph W) [G.LocallyFinite] (v : W) : ℕ :=
  if G.degree v = 5 then 1 else 0

def stamp (G : SimpleGraph W) [G.LocallyFinite] (v w : W) : ℕ :=
  if LastSite G v w then 1 else 0

def extra (G : SimpleGraph W) [G.LocallyFinite] (v : W) : ℕ :=
  if privateFive G v then 1 else 0

def charge (G : SimpleGraph W) [G.LocallyFinite] (a v : W) : ℕ :=
  if clash G a v then 1 else 0

variable (h : StripRules R)
include geo h

/-- Two claims in a window force the middle site to be large or shared. -/
theorem double_claim (high : 7 ≤ G.degree a) (l : Corner R a z t)
    (r : Corner R a t u) (ne : z ≠ u) (low : G.degree t ≤ 6)
    (b : G.degree z = 5 ∨ LastSite G z t ∨ LastSite G t u)
    (du : G.degree u = 5) : JointAt G t := by
  have zt := (Corner.rotate _ geo.triangular l).1
  have tu := (Corner.rotate _ geo.triangular r).1
  rcases b with five|last|⟨p,hp,tp,_⟩
  · exact h.guard high l.1 r.1 r.2.1 zt.symm tu ne five low du
  · by_contra v
    exact last_turn geo h high last l r v low du
  exact (joint_flanks geo h.toLastRules hp du ⟨_,r.2.1.symm,high⟩ tp tu).2

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
