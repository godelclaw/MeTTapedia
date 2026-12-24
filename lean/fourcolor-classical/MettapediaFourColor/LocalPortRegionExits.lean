import MettapediaFourColor.LocalPortRegionCrossed

/-!
# Two exits along a complementary circuit

A proper nonempty part of a circuit has two distinct exit edges.
For a part cut out by a component of the other complement, both
edges belong to the other matching. Thus their four ends are distinct.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Wall
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CubicFourEdgeConnectedSides
variable {S : V → Prop} {d w : V → V → Ink} {m : V} {R : V → V → V}

variable {A : SimpleGraph V} {u v : V}

omit [Fintype V] [DecidableEq V] in
theorem leave (a : A.Reachable x u) (b : S x) (c : ¬ S u) :
    ∃ i j, A.Reachable x i ∧ A.Adj i j ∧ S i ∧ ¬ S j := by
  rw [reachable_iff_reflTransGen] at a
  induction a with
  | refl => exact (c b).elim
  | @tail w z path e ih =>
    by_cases h : S w
    · exact ⟨_,_,(reachable_iff_reflTransGen _ _).mpr path,e,h,c⟩
    exact ih h

def Out (K F H : SimpleGraph V) (x u i j : V) :=
  (K \ F).Reachable x i ∧ (K \ F).Adj i j ∧ H.Adj i j ∧
  (K \ H).Reachable u i ∧ ¬ (K \ H).Reachable u j

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem out_of_edge (a : (K \ F).Reachable x i) (e : (K \ F).Adj i j)
    (b : (K \ H).Reachable u i) (c : ¬ (K \ H).Reachable u j) :
    Out K F H x u i j := by
  refine ⟨a,e,?_,b,c⟩
  by_contra n
  exact c (b.trans (SimpleGraph.Adj.reachable ⟨e.1,n⟩))

omit [DecidableEq V] in
include g in
theorem two_exits (p : Partner K F H x y) (a : (K \ F).Reachable x i)
    (b : (K \ F).Reachable x j) (c : (K \ H).Reachable u i) (n : ¬ (K \ H).Reachable u j) :
    ∃ i j k l, Out K F H x u i j ∧ Out K F H x u k l ∧ i ≠ k ∧ j ≠ l := by
  obtain ⟨r,s,z,e,w,d⟩ := leave (a.symm.trans b) c n
  have t := a.trans z
  have o := out_of_edge t e w d
  let T := (K \ F).deleteEdges {s(r, s)}
  have sub : T ≤ K \ F := fun _ _ h => h.1
  have path : T.Reachable r s :=
    Cap.detour (p.first.two g) e (fun _ _ _ l m => deleteEdges_adj.mpr ⟨l,m⟩)
  obtain ⟨k,l,walk,q,h,f⟩ := leave path w d
  have z' := out_of_edge (t.trans (walk.mono sub)) (sub q) h f
  have ne : s(k, l) ≠ s(r, s) := (deleteEdges_adj.mp q).2
  refine ⟨_,_,_,_,o,z',?_,?_⟩
  · rintro rfl
    exact ne (by rw [p.second.unique z'.2.2.1 o.2.2.1])
  rintro rfl
  exact ne (by rw [p.second.unique z'.2.2.1.symm o.2.2.1.symm])

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
