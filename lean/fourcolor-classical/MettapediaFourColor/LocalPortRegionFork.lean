import MettapediaFourColor.LocalPortRegionOpen

/-!
# A second pentagon forces an exit at a free spoke

The rim is i j k l m. The outer neighbours of i and m have a
common neighbour x. If the end of the m-spoke is off the i-circuit
then its phase is free. The first matching must take the edge from
the outer neighbour of i to x. The partner can spare the edge from
the outer neighbour of m to x.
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
namespace Five
variable {w : Fin 5 → V} {a b : Fin 5} {N : SimpleGraph V}

variable {m : V}


include sphere g in
theorem free_fork (u : Local.Rim K (around D) i j k l m)
    (t : Partner K F H i j) (apart : ¬ (K \ F).Reachable i j)
    (q : Site K F k l)
    (a : K.Adj (around D i j) x) (b : K.Adj (around D m i) x)
    (outsideI : ¬ (K \ F).Reachable i (around D m i)) :
    ∃ N, Partner K F N k l ∧ Ready K N := by
  obtain ⟨_,p⟩ := q
  have r := around_rho D sphere g
  have mi := t.off_arm u.mi.symm (u.step.step.step.step.ik r)
  have f : F.Adj m (around D m i) := by
    by_contra off
    exact outsideI (mi.reachable.trans
      (show (K \ F).Adj m (around D m i) from ⟨r.near u.mi,off⟩).reachable)
  have spare : (K \ F).Adj (around D m i) x := by
    refine ⟨b,fun h => ?_⟩
    have e := t.first.unique h f.symm
    exact g.triangle u.mi (r.near u.ij) (e ▸ a)
  have choose : F.Adj (around D i j) x := by
    by_contra off
    have start := t.off_arm (r.near u.ij) (r.away u.ij)
    have link : (K \ F).Adj (around D i j) x := ⟨a,off⟩
    exact outsideI (start.reachable.trans (link.reachable.trans spare.symm.reachable))
  have lm := p.rev.off_arm u.lm (u.step.step.ik r).symm
  have outsideJ := outside sphere g u t apart lm
  have free : ¬ Belt.either K F k l (around D m i) :=
    fun h => ((Cap.same_region t apart p _).mp h).elim outsideI outsideJ
  obtain ⟨N,v,e⟩ := p.spare g spare (fun h => free (.inl h)) (fun h => free (.inr h))
  exact ⟨N,v,fork sphere g u t.mark.1 v choose e⟩

include sphere g in
theorem locked_fork {z : V → F2} {U : Finset V}
    (state : Residual K (around D) z U) (u : Local.Rim K (around D) i j k l m)
    (t : Partner K F H i j) (q : Partner K F N k l)
    (a : K.Adj (around D i j) x) (b : K.Adj (around D m i) x) :
    (K \ F).Reachable i (around D m i) ∧ Same H N (around D m i) := by
  have apart := (state.sites t).1
  have path : (K \ F).Reachable i (around D m i) := by
    by_contra n
    obtain ⟨M,p,h⟩ := free_fork sphere g u t apart ⟨_,q⟩ a b n
    exact (state.sites p.symm).1 ((ready_iff sphere g p.symm).mp h)
  obtain ⟨M,p,keep⟩ := protected_step sphere g u t apart q
  have link := (Cap.same_region t apart p _).mpr (.inl path)
  exact ⟨path,fun v e => forced g p q link (keep v e)⟩

end Five

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
