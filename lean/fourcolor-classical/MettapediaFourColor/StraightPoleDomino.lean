import MettapediaFourColor.StraightPoleEndpointsGain

/-!
# Pairing the shared positions on a large rim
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

/-- A pentagonal rim position at a sees two adjacent large vertices
in addition to a. -/
def forkAt (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  ∃ p u v, G.Adj a p ∧ G.degree p = 5 ∧ G.Adj p u ∧ G.Adj p v ∧
    G.Adj u v ∧ 7 ≤ G.degree u ∧ 7 ≤ G.degree v

/-- Pair the flanks across an edge on the rim when there is a
second large vertex at that edge. -/
def domino (G : SimpleGraph W) [G.LocallyFinite] (a x y : W) :=
  G.degree x = 5 ∧ G.degree y = 5 ∧
    ∃ b, 7 ≤ G.degree b ∧ a ≠ b ∧ G.Adj b x ∧ G.Adj b y

omit [Fintype W] in
theorem domino_free (high : 7 ≤ G.degree a) (ax : G.Adj a x) (ay : G.Adj a y)
    (pair : domino G a x y) : ¬privateFive G x ∧ ¬privateFive G y := by
  obtain ⟨_,_,b,hb,ab,bx,by'⟩ := pair
  exact ⟨fun p => p.2 ⟨a,b,ab,ax.symm,high,bx.symm,hb⟩,
    fun p => p.2 ⟨a,b,ab,ay.symm,high,by'.symm,hb⟩⟩

include geo
theorem paired_once (low : ¬Touch G a) (free : ¬forkAt G a)
    (ax : G.Adj a x) (ay : G.Adj a y) (az : G.Adj a z)
    (xy : G.Adj x y) (yz : G.Adj y z) (ne : x ≠ z)
    (first : domino G a x y) (last : domino G a y z) : False := by
  obtain ⟨dx,dy,u,hu,au,ux,uy⟩ := first
  obtain ⟨_,dz,v,hv,av,vy,vz⟩ := last
  have uv : u ≠ v := by
    rintro rfl
    exact au (unique_middle geo dy ay uy xy.symm yz ne ax az ux vz)
  rcases next_side geo dy xy.symm ay.symm uy.symm vy.symm ax.symm ux.symm au
      (by rintro rfl; omega) av uv with t|t
  · exact low ⟨_,t,hv⟩
  exact free ⟨_,_,_,ay,dy,uy.symm,vy.symm,t,hu,hv⟩

theorem paired_middle (h : StripRules R) (high : 7 ≤ G.degree a) (safe : quietRim G a)
    (l : Corner R a x y) (r : Corner R a y z) (ne : x ≠ z)
    (dx : G.degree x = 5) (dz : G.degree z = 5) :
    domino G a x y ∨ domino G a y z := by
  have back := (Corner.rotate _ geo.triangular l).1.symm
  have fore := (Corner.rotate _ geo.triangular r).1
  have low : G.degree y ≤ 6 := le_of_not_gt fun m => safe.1 ⟨_,r.1,m⟩
  have j := h.guard high l.1 r.1 r.2.1 back fore ne dx low dz
  have dy : G.degree y = 5 := by
    have := geo.minimum_degree y
    by_contra v
    exact safe.2 _ r.1 ⟨⟨by omega,j,_,r.2.1,fore,dz⟩,
      .inl ⟨_,_,l.1,r.2.1,back,fore,ne,dx,dz⟩⟩
  obtain ⟨u,v,uv,yu,hu,yv,hv⟩ := j
  obtain ⟨b,yb,hb,ab⟩ : ∃ b, G.Adj y b ∧ 7 ≤ G.degree b ∧ a ≠ b := by
    by_cases au : a = u
    · exact ⟨_,yv,hv,au.symm ▸ uv⟩
    exact ⟨_,yu,hu,au⟩
  rcases next_side geo dy r.1.symm back fore yb l.1 r.2.1 ne ab
      (by rintro rfl; omega) (by rintro rfl; omega) with bx|bz
  · exact .inl ⟨dx,dy,b,hb,ab,bx.symm,yb.symm⟩
  exact .inr ⟨dy,dz,b,hb,ab,yb.symm,bz.symm⟩

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
