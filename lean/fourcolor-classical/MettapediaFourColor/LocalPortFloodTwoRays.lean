import MettapediaFourColor.LocalPortFloodRaySpread

/-!
# Two different first steps force all five neighbours to be hexagons
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
variable [Finite W] [H.LocallyFinite] {R : Data H}
  {v s t x y p : W}

theorem two_rays {w : W} (b : Belt H v) (b' : Belt H w) (geo : WheelGeometricDomain.Data R)
    (far : ¬CloseTwo H v p) (far' : ¬CloseTwo H w p) (five : H.degree p = 5)
    (l : Ray H v s x) (r : Ray H w t y)
    (away : x ≠ y) (remote : ¬H.Adj x y)
    (a : H.Adj p x) (c : H.Adj p y) : Isolated H p := by
  let m : H.Dart := ⟨(p,x),a⟩
  let z (i : Index 0) := petal R m i
  have adj (i j) : H.Adj (z i) (z j) ↔ Near i j :=
    (petal_edge_iff R m geo.cyclic (n := 0) five geo.triangular
      geo.triangle_facial i j).trans (or_congr eq_comm eq_comm)
  obtain ⟨i,eq⟩ : ∃ i, z i = y := WheelNeighborhood.covers R m geo.cyclic (n := 5) five c
  have distinct : (0 : Index 0) ≠ i := fun h =>
    away ((congrArg z h).trans eq)
  have miss : ¬Near 0 i := fun h => remote (eq ▸ (adj 0 i).mpr h)
  refine ⟨five,?_⟩
  intro u e
  obtain ⟨j,rfl⟩ : ∃ j, z j = u := WheelNeighborhood.covers R m geo.cyclic (n := 5) five e
  have test : ∀ i j : Index 0, 0 ≠ i → ¬Near 0 i →
      j = 0 ∨ j = i ∨ Near 0 j ∨ Near i j := by unfold Near; decide
  rcases test i j distinct miss with h|h|h|h
  · rw [h]
    exact b.single _ _ l.stem l.edge l.far l.one
  · rw [h,eq]
    exact b'.single _ _ r.stem r.edge r.far r.one
  · exact l.spread geo b far five a e ((adj 0 j).mpr h)
  exact r.spread geo b' far' five c e (eq ▸ (adj i j).mpr h)


/-- The two sites can lead to different large faces. The five-step
exclusion then keeps their two incoming directions apart. -/
theorem isolated_of_sites (geo : WheelGeometricDomain.Data R)
    (five : H.degree p = 5)
    (around : ∀ v, 7 ≤ H.degree v → (∃ r : H.Walk p v, r.length ≤ 3) →
      ExceptBall H v 5 v ∧ Belt H v)
    (far : ∀ v, 7 ≤ H.degree v → ¬CloseTwo H v p)
    (sites : TwoSites H p) : Isolated H p := by
  have ray (s) (e : ContactSite H p s) : ∃ v x, 7 ≤ H.degree v ∧
      ExceptBall H v 5 v ∧ Belt H v ∧ H.Adj p x ∧ Ray H v s x := by
    obtain ⟨_,⟨x,a,c⟩,v,d,hi⟩ := e
    obtain ⟨off,b⟩ := around v hi ⟨.cons a (.cons c (.cons d .nil)),by simp⟩
    exact ⟨v,x,hi,off,b,a,b.ray (far v hi) five a c d⟩
  obtain ⟨s,t,n,u,z⟩ := sites
  obtain ⟨v,x,h,off,b,a,l⟩ := ray s u
  obtain ⟨w,y,k,_,b',c,r⟩ := ray t z
  apply two_rays b b' geo (far _ h) (far _ k) five l r _ _ a c
  · intro eq
    subst y
    have same := ((((off.step l.edge.symm).step l.stem.symm).step r.stem).step r.edge).here k
    subst w
    exact l.disjoint r n rfl
  intro e
  have same := (((((off.step l.edge.symm).step l.stem.symm).step e).step r.stem).step r.edge).here k
  subst w
  exact l.apart r n (across geo) e

end Flood

end
end FourColor.Augment.Local.Port.Height
