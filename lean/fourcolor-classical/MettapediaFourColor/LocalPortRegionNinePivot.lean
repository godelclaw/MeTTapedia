import MettapediaFourColor.LocalPortRegionSpareCost

/-!
# New marks on a tight circuit

At a blocked pentagon, a nine-vertex circuit at x has at least
four vertices on the other circuit through x and two on the one
through y. This leaves too little room for the four spare ends.
The new mark lies on the nine-vertex circuit, away from xy.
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

include sphere g in
theorem nine_pivot (five : Cap.Five K x y) (p : Partner K F H x y)
    (a : ¬ Belt.Success K F) (z : Crossed K F H (around D) x y)
    (small : (side ((K \ F).Reachable x)).card ≤ 9) : ∃ i j, Pivot K F H x y i j := by
  obtain ⟨_,s⟩ := (Cap.wall_circuit g p.first x).potential D sphere g
  obtain ⟨i,j,h,b⟩ := z.2 _ s
  have n : ¬ (K \ F).Reachable x y := fun q => a ⟨_,_,_,p,.here q⟩
  have c := component p.symm n
  have hi := c.thin.count (T := side ((K \ F).Reachable x)) (fun _ _ v _ _ => mem_side.mpr v)
  have chord := b.resolve_right (fun l =>
    (by omega : width K ((K \ F).Reachable x) < 13).not_ge l.1)
  have near := four_near g p h chord
  have far := far_source g five p a
  have eq := split_count (F := F)
    (show ¬ (K \ H).Reachable x y from fun q => a ⟨_,_,_,p,.step p (.here q)⟩)
  exact pivot_of_few_spares g five p a (by omega)

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Pivot.new_mark (p : Partner K F H x y) (q : Pivot K F H x y i j) :
    i ≠ x ∧ i ≠ y ∧ j ≠ x ∧ j ≠ y := by
  have a := q.1.2.2.1
  have b := q.1.2.1.2
  exact ⟨by rintro rfl; exact b ((p.second.unique a p.mark.2).symm ▸ p.mark.1),
    by rintro rfl; exact b ((p.second.unique a p.mark.2.symm).symm ▸ p.mark.1.symm),
    by rintro rfl; exact b ((p.second.unique a.symm p.mark.2).symm ▸ p.mark.1.symm),
    by rintro rfl; exact b ((p.second.unique a.symm p.mark.2.symm).symm ▸ p.mark.1)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Pivot.travel (p : Partner K F H x y) (q : Pivot K F H x y i j) :
    ∃ M, Partner K H M i j ∧ M ≠ F ∧ Travel K F M := by
  obtain ⟨M,t,a⟩ := q.2.2
  exact ⟨_,t,a,.step (.step .start p) t⟩

include sphere g in
theorem two_or_pivot (internal : CubicDualInternallySixConnected K) (large : 13 ≤ Fintype.card V)
    (u : Local.Rim K (around D) x y k l m) (p : Partner K F H x y)
    (small : (side ((K \ F).Reachable x)).card ≤ 9) :
    Twice K F ∨ ∃ i j, Pivot K F H x y i j := by
  by_cases a : Belt.Success K F
  · exact .inl (.inl (once sphere g a))
  have five : Cap.Five K x y := ⟨m,l,k,u.mi.symm,u.lm.symm,u.kl.symm,u.jk.symm⟩
  exact (two_or_interlocked sphere g internal large u p).imp_right
    fun t => nine_pivot sphere g five p a t.1.1 small

include sphere g in
theorem residual_pivot {z : V → F2} {U : Finset V} (state : Residual K (around D) z U)
    (internal : CubicDualInternallySixConnected K) (large : 13 ≤ Fintype.card V)
    (u : Local.Rim K (around D) x y k l m) (p : Partner K F H x y)
    (small : (side ((K \ F).Reachable x)).card ≤ 9) :
    ∃ i j M, (K \ F).Reachable x i ∧ (K \ F).Adj i j ∧
      (i ≠ x ∧ i ≠ y ∧ j ≠ x ∧ j ≠ y) ∧ Partner K H M i j ∧ M ≠ F ∧ Travel K F M := by
  have a : ¬ Belt.Success K F := by
    rintro ⟨_,_,_,t,w⟩
    exact state.no_escape t w
  have five : Cap.Five K x y := ⟨m,l,k,u.mi.symm,u.lm.symm,u.kl.symm,u.jk.symm⟩
  obtain ⟨i,j,q⟩ := nine_pivot sphere g five p a
    (all_cross sphere g state internal large u p).1.1 small
  obtain ⟨_,t,b,v⟩ := q.travel p
  exact ⟨_,_,_,q.1.1,q.1.2.1,q.new_mark p,t,b,v⟩

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
