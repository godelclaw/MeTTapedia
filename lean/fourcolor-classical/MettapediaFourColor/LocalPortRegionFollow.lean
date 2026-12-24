import MettapediaFourColor.LocalPortRegionInward

/-!
# Following the inward sectors of a circuit

If the second circuit never takes an inward spoke, its potential
agrees all along the inside of the first circuit. It separates that
circuit from the second matching's circuit at the far endpoint.
This is precisely the disjointness needed for a pentagon exchange.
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

omit [DecidableEq V] in
include g in
theorem follow (r : Rho K R) (s : Sides K R (Cap.wall K F x) d)
    (t : Sides K R (Cap.wall K H x) w) (f : Local.Full K F)
    (a : Quiet K F x y d w) (xy : F.Adj x y) (path : (K \ F).Reachable x i) :
    ∃ j, K.Adj i j ∧ (d i j).2 ≠ (d x y).2 ∧ w i j = w x (Local.back R x y) := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl =>
    have u := f.sub xy
    have v := r.near u
    have eq : d x (R x y) = d x y := by
      rw [s.glue u,← ink_zero,s.edge u.symm,Cap.wall_val u.symm]
      simp [inkOff,xy.symm]
    refine ⟨_,r.near v,?_,rfl⟩
    rw [s.glue v,← eq]
    exact (toggle s (.refl _) ⟨v,fun h => r.away u (f.unique h xy)⟩).symm
  | @tail u v walk e ih =>
    obtain ⟨k,b,q,h⟩ := ih
    have z := (reachable_iff_reflTransGen _ _).mpr walk
    have transfer (j : V) (l : K.Adj u j) (n : (d u j).2 ≠ (d x y).2) :
        w u j = w x (Local.back R x y) := (same_inside g r s t a z l b n q).trans h
    by_cases c : (d v u).2 = (d x y).2
    · have off := (toggle s z e).trans_eq c
      exact ⟨_,r.near e.1.symm,by rw [s.glue e.1.symm]; exact off,
        (t.glue e.1.symm).trans (transfer _ e.1 off)⟩
    exact ⟨_,e.1.symm,c,(t.glue e.1).symm.trans
      (transfer _ (r.near e.1) (by rwa [s.glue e.1]))⟩

omit [DecidableEq V] in
include g in
theorem disjoint (r : Rho K R) (s : Sides K R (Cap.wall K F x) d)
    (t : Sides K R (Cap.wall K H x) w)
    (p : Partner K F H x y) (a : Quiet K F x y d w) (apart : ¬ (K \ H).Reachable x y) :
    ∀ i, (K \ F).Reachable x i → ¬ (K \ H).Reachable y i := by
  intro i e h
  obtain ⟨j,l,_,q⟩ := follow g r s t p.first a p.mark.1 e
  exact Cap.corner_start g r t p.second p.mark.2
    (q.symm.trans (Cap.off_side g r p.second t p.edge apart h l))

include sphere g in
theorem pierce (five : Cap.Five K x y) (p : Partner K F H x y)
    (s : Sides K (around D) (Cap.wall K F x) d) (a : ¬ Belt.Success K F) :
    ∃ i j, Pierces K F H x y d i j := by
  by_contra no
  obtain ⟨_,t⟩ := (Cap.wall_circuit g p.second x).potential D sphere g
  have far : ¬ (K \ H).Reachable x y := fun b => a ⟨_,_,_,p,.step p (.here b)⟩
  exact a (five.exchange_of_disjoint g p (disjoint g (around_rho D sphere g) s t p
    (quiet_of_avoid t p.first no) far))

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
