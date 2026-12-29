import MettapediaFourColor.LocalPortLevyRim

/-! # A triple at a seven can spend at most six half-units -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
open Straight.Surround Straight.Surround.LeafPay Wheel.Parallel Wheel.Parallel.Plate
open Curvature.Seam (Heavy Tips)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s t : Finset W} {h p q x y z u v a b c e f j : W}
  [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}

variable [Fintype W]
include geo

omit [Fintype W] in
theorem marked_turn [Finite W] {r : Fin 5 → W} (m : q ∈ s) (o : RimAt R q r)
    (out : r 0 ∉ s) (clear : Ray.Clear R s)
    (b : r 4 ∈ s)
    (l : Attached G s (r 1) q) (e : Attached G s (r 4) q) : False := by
  let := Fintype.ofFinite W
  obtain ⟨x,mx,lx,qx⟩ := l
  obtain ⟨y,my,ey,qy⟩ := e
  have t := o.edge geo.triangular
  have two : r 2 ∈ s := by
    rcases EndCount.two_facets geo (o.spoke 1) (o.spoke 0) (t 0).symm
      (o.spoke 2) (t 1) (o.dist.ne (by decide)) qx lx with rfl|rfl
    · contradiction
    exact mx
  have three : r 3 ∈ s := by
    rcases EndCount.two_facets geo (o.spoke 4) (o.spoke 0) (t 4)
      (o.spoke 3) (t 3).symm (o.dist.ne (by decide)) qy ey with rfl|rfl
    · contradiction
    exact my
  exact clear m (o.add 2) two three b

theorem only_one (sub : s ⊆ Fives G) (clear : Ray.Clear R s) (out : h ∉ s)
    (a : p ∈ s) (m : q ∈ s) (b : x ∈ s) (hp : G.Adj h p) (hq : G.Adj h q)
    (hx : G.Adj h x) (qp : G.Adj q p) (qx : G.Adj q x) (ne : p ≠ x) :
    ¬(Attached G s p q ∧ Attached G s x q) := by
  obtain ⟨r,o,rfl⟩ := RimAt.around geo
    (show G.degree q = 5 from (Finset.mem_filter.mp (sub m)).2) hq.symm
  have side (y) (hy : G.Adj (r 0) y) (qy : G.Adj q y) : y = r 1 ∨ y = r 4 :=
    EndCount.two_facets geo (o.spoke 0) (o.spoke 1) (o.edge geo.triangular 0)
      (o.spoke 4) (o.edge geo.triangular 4).symm (o.dist.ne (by decide)) qy hy
  rintro ⟨l,e⟩
  rcases side p hp qp with rfl|rfl <;> rcases side x hx qx with rfl|rfl
  · contradiction
  · exact marked_turn geo m o out clear b l e
  · exact marked_turn geo m o out clear a e l
  contradiction

theorem triple (sub : s ⊆ Fives G) (clear : Ray.Clear R s) (out : h ∉ s)
    (deg : G.degree h = 7)
    (a : p ∈ s) (m : q ∈ s) (b : x ∈ s) (hp : G.Adj h p) (hq : G.Adj h q)
    (hx : G.Adj h x) (qp : G.Adj q p) (qx : G.Adj q x) (ne : p ≠ x)
    (l : ¬Inside G s h p) (e : ¬Inside G s h x) :
    edge G s h p q + edge G s h q x ≤ 6 := by
  have no := only_one geo sub clear out a m b hp hq hx qp qx ne
  have both := mid_at a b hp hx qp qx ne
  simp only [edge,a,m,b,true_and,ite_true,fee,l,e,both,ite_false,true_or,false_or,deg,
    true_implies]
  by_cases f : Ray.Fork G s q <;> simp only [f,ite_true,ite_false,false_and,true_and] <;> grind

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
