import MettapediaFourColor.LocalPortSpreadRuns

/-!
# Two contacts on one level share a third edge at that level
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Sheets
open Fence FourColor.Augment.Local.Port.Dual
open Dual.Moment.Chamber.LowFaces Dual.Moment.Chamber.SideBit
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
  {p : V → F2} {d e : G.Dart} {i : F2} {x y z : Face D}
  {A : Face D → Prop}

def link (D : Data G) (A : Face D → Prop) (p : V → F2) (i : F2) (x y : Face D) :=
  ∃ d : G.Dart, clear D A d ∧ p d.fst = i ∧ left D d = x ∧ outer D d = y

theorem flip (u : PhaseTag D A p) (h : link D A p i x y) :
    link D A p i y x := by
  obtain ⟨d,a,b,rfl,rfl⟩ := h
  exact ⟨d.symm,⟨a.2,a.1⟩,((u d).mp a).symm.trans b,rfl,rfl⟩

include sphere g in
theorem third (u : PhaseTag D A p) (a : clear D A d) (b : p d.fst = i)
    (c : clear D A (advance D d)) :
    link D A p i (outer D (advance D d)) (outer D d) := by
  refine ⟨spoke D d,?_,((u d).mp a).symm.trans b,beside _,behind sphere g _⟩
  unfold clear
  rw [beside,behind sphere g]
  exact ⟨c.2,a.2⟩

include sphere g in
theorem close (h : ShortRuns D A) (u : PhaseTag D A p)
    (a : link D A p i x y) (b : link D A p i x z) :
    y = z ∨ link D A p i y z := by
  obtain ⟨d,v,t,l,rfl⟩ := a
  obtain ⟨e,w,s,r,rfl⟩ := b
  obtain ⟨m,k⟩ := local_pair h u (l ▸ v.1) i
  have f := k d l v t
  have j := k e r w s
  rcases f with f|f <;> rcases j with j|j <;> subst d e
  · exact .inl rfl
  · exact .inr (flip u (third sphere g u v t w))
  · exact .inr (third sphere g u w s v)
  exact .inl rfl

open GoertzelV24CyclicFiveFaceIntersections

include sphere g in
theorem one_level (five : CyclicallyFiveEdgeConnected G)
    (a : link D A p 0 x y) (b : link D A p 1 x y) : False := by
  obtain ⟨d,_,t,rfl,rfl⟩ := a
  obtain ⟨e,_,s,l,r⟩ := b
  have two := BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere
  have uniq := pairwiseUniqueSharedInteriorEdges_of_cyclicallyFiveEdgeConnected D two g.conn
    sphere.spherical sphere.vertexRotationCyclic five
  have eq : e = d := (ActualDualRotation.darts D.toRotationSystem two uniq).injective
    (SimpleGraph.Dart.ext _ _ (Prod.ext l r))
  subst e
  exact zero_ne_one (t.symm.trans s)

end Sheets

end
end FourColor.Augment.Local.Port.Height
