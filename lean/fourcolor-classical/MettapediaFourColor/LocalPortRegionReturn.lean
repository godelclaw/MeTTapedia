import MettapediaFourColor.LocalPortRegionInterior

/-!
# The return through the interior

Follow the second circuit away from the first without using the
crossing edge again. On first return its matching spoke has a
different endpoint on the first circuit. All intermediate vertices
lie strictly inside and the second circuit carries the whole walk.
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

def Journey (K F H : SimpleGraph V) (x : V) (d : V → V → Ink) (i j k : V) :=
  Interior K F x d (d i j) k ∧ (K \ H).Reachable x k ∧
  (Cap.inside (K \ H) (Interior K F x d (d i j))).Reachable j k

def ReturnArc (K F H : SimpleGraph V) (x y : V) (d : V → V → Ink) (i j : V) :=
  ∃ k l, Journey K F H x d i j k ∧ Pierces K F H x y d l k ∧ l ≠ i

omit [DecidableEq V] in
include g in
theorem Journey.extend (r : Rho K R) (s : Sides K R (Cap.wall K F x) d)
    (full : Local.Full K F) (a : Journey K F H x d i j k) (p : Pierces K F H x y d i j)
    (e : (K \ H).Adj k l) (ne : s(k, l) ≠ s(j, i)) :
    Journey K F H x d i j l ∨ ReturnArc K F H x y d i j := by
  have far := a.2.1.trans e.reachable
  by_cases z : (K \ F).Reachable x l
  · have f : F.Adj l k := by
      by_contra no
      exact a.1.1 (z.trans (SimpleGraph.Adj.reachable (show (K \ F).Adj l k from ⟨e.1.symm,no⟩)))
    have eq : d l k = d i j := by
      rw [← a.1.2 _ e.1,← ink_zero,s.edge e.1.symm,show s(l, k) = s(k, l) from Sym2.eq_swap,
        Cap.wall_quiet a.1.1]
    refine .inr ⟨_,_,a,⟨z,f,by rw [eq]; exact p.2.2.1,far,e.symm⟩,?_⟩
    rintro rfl
    exact ne (by rw [full.unique f p.2.1])
  have h := a.1.step g r s e.1 z
  exact .inl ⟨h,far,a.2.2.trans (SimpleGraph.Adj.reachable ⟨e,a.1,h⟩)⟩

omit [DecidableEq V] in
include g in
theorem Pierces.returns (r : Rho K R) (s : Sides K R (Cap.wall K F x) d)
    (p : Partner K F H x y) (a : Pierces K F H x y d i j)
    (outside : ¬ (K \ F).Reachable x j) : ReturnArc K F H x y d i j := by
  let T := (K \ H).deleteEdges {s(j, i)}
  have e := a.2.2.2.2
  have path : T.Reachable j i :=
    Cap.detour (p.second.two g) e.symm (fun _ _ _ l n => deleteEdges_adj.mpr ⟨l,n⟩)
  suffices ∀ v, T.Reachable j v → Journey K F H x d i j v ∨ ReturnArc K F H x y d i j by
    exact (this i path).resolve_left (fun h => h.1.1 a.1)
  intro v walk
  rw [reachable_iff_reflTransGen] at walk
  induction walk with
  | refl => exact .inl ⟨enter g r s e.1 outside,a.2.2.2.1.trans e.reachable,.refl _⟩
  | tail _ l ih =>
    rcases ih with start|done
    · exact start.extend g r s p.first a l.1 (deleteEdges_adj.mp l).2
    exact .inr done

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
