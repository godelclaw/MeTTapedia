import MettapediaFourColor.LocalPortRegionBoundary

/-!
# An exit seen from the two outer ends

Write the rim i j k l m. F takes ij and kl. Change its partner so
that the sole common edge is kl. A path in the new complement joining
the outside ends at i and m already finishes. If mi itself is absent
from the new partner the shorter path through mi works instead.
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
theorem ends_iff (u : Local.Rim K (around D) i j k l m)
    (a : F.Adj i j) (q : Partner K F N k l) :
    Ready K N ↔ (K \ N).Reachable i m := by
  have r := around_rho D sphere g
  have jk := q.symm.off_arm u.jk.symm (u.step.ik r)
  have ij := q.off_other a (u.ik r) (u.step.step.step.ik r).symm
  have lm := q.rev.symm.off_arm u.lm (u.step.step.ik r).symm
  have ki := jk.reachable.trans ij.symm.reachable
  rw [ready_iff sphere g q.symm]
  exact ⟨fun h => ki.symm.trans (h.trans lm.reachable),
    fun h => ki.trans (h.trans lm.symm.reachable)⟩

include sphere g in
theorem outer_exit (u : Local.Rim K (around D) i j k l m)
    (a : F.Adj i j) (q : Partner K F N k l)
    (path : (K \ N).Reachable (around D i j) (around D m i)) : Ready K N := by
  apply (ends_iff sphere g u a q).mpr
  by_cases mi : N.Adj m i
  · have r := around_rho D sphere g
    have iz : (K \ N).Adj i (around D i j) :=
      ⟨r.near u.ij,fun h => (r.corner g u.mi.symm u.ri).1 (q.second.unique h mi.symm)⟩
    have mz : (K \ N).Adj m (around D m i) :=
      ⟨r.near u.mi,fun h => (r.away u.mi) (q.second.unique h mi)⟩
    exact iz.reachable.trans (path.trans mz.symm.reachable)
  exact (show (K \ N).Adj m i from ⟨u.mi,mi⟩).symm.reachable

include sphere g in
theorem fork (u : Local.Rim K (around D) i j k l m)
    (a : F.Adj i j) (q : Partner K F N k l)
    (b : F.Adj (around D i j) x) (c : (K \ N).Adj (around D m i) x) :
    Ready K N := by
  have d := Clock.remote g (around_rho D sphere g) u.step
  exact outer_exit sphere g u a q
    ((q.off_other b d.2.1 d.2.2.1).reachable.trans c.symm.reachable)

include sphere g in
theorem protected_fork (u : Local.Rim K (around D) i j k l m)
    (t : Partner K F H i j) (apart : ¬ (K \ F).Reachable i j)
    (q : Site K F k l) (b : F.Adj (around D i j) x)
    (c : (K \ H).Adj (around D m i) x) :
    ∃ N, Partner K F N k l ∧ Same H N (around D m i) ∧ Ready K N := by
  obtain ⟨_,p⟩ := q
  obtain ⟨N,v,z⟩ := protected_step sphere g u t apart p
  refine ⟨N,v,z,fork sphere g u t.mark.1 v b ⟨c.1,?_⟩⟩
  intro f
  obtain ⟨w,e⟩ := t.second.hit (around D m i)
  exact c.2 (v.second.unique (z w e) f ▸ e)

end Five

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
