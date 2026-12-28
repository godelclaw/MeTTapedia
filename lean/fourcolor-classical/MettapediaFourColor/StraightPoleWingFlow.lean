import MettapediaFourColor.StraightPolePushedSix

/-!
# A joint direction on every eligible edge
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

namespace EndCount
open scoped Classical

/-- In a failed instance, no request can be sent to a hexagon.
If a request reaches another heptagon, neither possible wing
on the receiving side can be a pentagon. -/
structure QuietWings (G : SimpleGraph W) [G.LocallyFinite] : Prop where
  same : ¬ SameWings G
  opposite : ¬ OppositeWings G
  higher : ∀ ⦃a b⦄, Push G a b → 7 ≤ G.degree b

def transfer (G : SimpleGraph W) [G.LocallyFinite] (a b : W) : ℕ :=
  if Push G a b then 1 else 0

def inward (G : SimpleGraph W) [G.LocallyFinite] (b : W) :=
  ∑ a ∈ G.neighborFinset b, transfer G a b

def outward (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  ∑ b ∈ G.neighborFinset a, transfer G a b

include geo in
theorem two_facets (ab : G.Adj a b) (ax : G.Adj a x) (bx : G.Adj b x)
    (ay : G.Adj a y) (by' : G.Adj b y) (xy : x ≠ y)
    (ap : G.Adj a p) (bp : G.Adj b p) : p = x ∨ p = y := by
  by_cases e : p = x
  · exact .inl e
  exact .inr (second_side geo ab ax bx ap bp ay by' (Ne.symm e) xy)

include geo in
theorem arrival (quiet : QuietWings G) (hit : Push G a b) (db : G.degree b = 7)
    (ap : G.Adj a p) (bp : G.Adj b p) :
    G.degree p = 5 ∧ ∀ z, G.Adj p z → G.Adj b z → G.degree z ≠ 5 := by
  obtain ⟨da,_,ab,x,y,t,ax,bx,ay,by',ne,at',xt,dx,dy,dt⟩ := hit
  rcases two_facets geo ab ax bx ay by' ne ap bp with rfl|rfl
  · exact ⟨dx, fun z xz bz dz => quiet.same
      ⟨a,b,p,y,t,z,ab,ax,bx,ay,by',ne,at',xt,bz,xz,da,db,dx,dy,dt,dz⟩⟩
  exact ⟨dy, fun z yz bz dz => quiet.opposite
    ⟨a,b,x,p,t,z,ab,ax,bx,ay,by',ne,at',xt,bz,yz,da,db,dx,dy,dt,dz⟩⟩

end EndCount

end
end FourColor.Augment.Local.Straight.Surround
