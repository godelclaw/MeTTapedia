import MettapediaFourColor.StraightPoleEndProjection

/-!
# A double middle has a shared neighbour on the same pair of rims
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

/-- The extra direct claim at a leaf can be used only by its unique
neighbour of degree five. -/
def leafFor (G : SimpleGraph W) [G.LocallyFinite] (p x : W) :=
  G.degree x = 5 ∧ twinEnd G x ∧ G.Adj x p ∧
    ∀ y, G.Adj x y → G.degree y = 5 → y = p

/-- A double middle with the common flank continuing at one of
the two centres. The rim at that centre has four consecutive fives. -/
def doubleRun (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  3 ≤ (rim_fives G p).card ∧
  ∃ a b x, a ≠ b ∧ G.Adj a p ∧ G.Adj b p ∧ 7 ≤ G.degree a ∧ 7 ≤ G.degree b ∧
    interiorAt G a p ∧ interiorAt G b p ∧ G.Adj a x ∧ G.Adj b x ∧ G.Adj p x ∧
    G.degree x = 5 ∧ interiorAt G a x

omit [Fintype W] in
theorem other_five (inside : interiorAt G a p) (x : W) :
    ∃ y, G.Adj p y ∧ G.Adj a y ∧ G.degree y = 5 ∧ x ≠ y := by
  obtain ⟨y,z,ne,ay,az,py,pz,dy,dz⟩ := inside
  by_cases e : x = y
  · exact ⟨_,pz,az,dz,e.symm ▸ ne⟩
  exact ⟨_,py,ay,dy,e⟩

omit [Fintype W] in
theorem long_run (d : doubleRun G p) :
    ∃ a, 7 ≤ G.degree a ∧ G.Adj a p ∧ (G.degree p = 5 → runFour G a) := by
  obtain ⟨_,a,b,x,_,ap,_,ha,_,u,_,ax,_,px,dx,w⟩ := d
  obtain ⟨y,py,ay,dy,xy⟩ := other_five u x
  obtain ⟨z,xz,az,dz,pz⟩ := other_five w p
  exact ⟨a,ha,ap,fun dp => ⟨_,_,_,_,ay,ap,ax,az,py.symm,px,xz,xy.symm,pz,dy,dp,dx,dz⟩⟩

include geo
theorem middle_branch (dp : G.degree p = 5)
    (ab : a ≠ b) (ap : G.Adj a p) (bp : G.Adj b p)
    (u : interiorAt G a p) (v : interiorAt G b p)
    (ax : G.Adj a x) (bx : G.Adj b x) (px : G.Adj p x) (dx : G.degree x = 5) :
    3 ≤ (rim_fives G p).card := by
  classical
  obtain ⟨y,py,ay,dy,xy⟩ := other_five u x
  obtain ⟨z,pz,bz,dz,xz⟩ := other_five v x
  have yz : y ≠ z := by
    rintro rfl
    exact ab (unique_middle geo dp ap bp px py xy ax ay bx bz)
  have incl : ({x,y,z} : Finset W) ⊆ rim_fives G p := by
    simp [Finset.insert_subset_iff,rim_fives,px,py,pz,dx,dy,dz]
  have sub := Finset.card_le_card incl
  simpa [xy,xz,yz] using sub

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
