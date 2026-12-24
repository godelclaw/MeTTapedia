import MettapediaFourColor.LocalPortRegionMeet

/-!
# Turning the mark away from a five-vertex side

If the original matching is unfinished, one change leads to a ready
matching. The winning mark is on the same pentagon. For the other end
of the original mark we reverse the walk and use that preservation of
the unmarked circuit choices works in both directions.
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
variable {S : V → Prop} {d : K.Dart} {m : V} {R : V → V → V}

variable {N : SimpleGraph V}

include sphere g in
theorem turn_back (u : Local.Rim K (around D) i j k l m)
    (t : Partner K F H i j) (apart : ¬ (K \ F).Reachable i j)
    (q : Site K F m l) (a : F.Adj (around D j k) x) (b : (K \ H).Adj (around D k l) x) :
    ∃ N, Partner K F N l m ∧ Five.Same N H (around D k l) ∧ Ready K N := by
  obtain ⟨_,s⟩ := q
  obtain ⟨N,⟨p,h⟩,_⟩ := Five.restore g t apart (show Site K F l m from ⟨_,s.rev⟩)
  have keep := Five.retained sphere g u.step.step.step p (Five.apart_at t apart p)
    t (Five.reverse_copy t apart p h)
  refine ⟨N,p,keep,(Five.ready_iff sphere g p.symm).mpr ?_⟩
  have r := around_rho D sphere g
  have lk := p.symm.off_arm u.kl.symm (u.step.step.ik r)
  have ij := p.off_other t.mark.1 (u.step.step.step.ik r).symm u.mi.ne.symm
  have im := p.rev.symm.off_arm u.mi (u.step.step.step.ik r).symm
  suffices (K \ N).Reachable k j from
    lk.reachable.trans (this.trans (ij.symm.reachable.trans im.symm.reachable))
  by_cases jk : N.Adj j k
  · have c : (K \ N).Adj k (around D k l) :=
      ⟨r.near u.kl,fun e => (r.corner g u.jk.symm u.rk).1 (p.second.unique e jk.symm)⟩
    have d : (K \ N).Adj j (around D j k) :=
      ⟨r.near u.jk,fun e => (r.away u.jk) (p.second.unique e jk)⟩
    have e : (K \ N).Adj (around D k l) x := ⟨b.1,fun v => b.2 (keep x v)⟩
    have z := Clock.remote g r u.step.step
    have f := p.off_other a z.2.1 z.2.2.1
    exact c.reachable.trans (e.reachable.trans (f.symm.reachable.trans d.symm.reachable))
  exact (show (K \ N).Adj j k from ⟨u.jk,jk⟩).symm.reachable

include sphere g in
theorem turn (internal : CubicDualInternallySixConnected K) (large : 13 ≤ Fintype.card V)
    (u : Local.Rim K (around D) i j k l m)
    (t : Partner K F H i j) (apart : ¬ (K \ F).Reachable i j)
    (h : Isolated K H i j S)
    (small : (side S).card ≤ 5 ∨ (side fun v => ¬ S v).card ≤ 5) :
    ∃ N, (Partner K F N k l ∨ Partner K F N l m) ∧ Ready K N := by
  have r := around_rho D sphere g
  rcases small with small|small
  · obtain ⟨q,x,a,b⟩ := supplied g internal large r u t apart h small
    obtain ⟨N,p,_,win⟩ := Five.protected_fork sphere g u t apart q a b
    exact ⟨N,.inl p,win⟩
  obtain ⟨q,x,a,b⟩ := supplied g internal large (r.reverse g) (u.mirror g r).step
    t.rev (fun z => apart z.symm) h.rev small
  rw [Local.back,u.rj] at a
  rw [Local.back,u.rk] at b
  obtain ⟨N,p,_,win⟩ := turn_back sphere g u t apart q a b
  exact ⟨N,.inr p,win⟩

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
