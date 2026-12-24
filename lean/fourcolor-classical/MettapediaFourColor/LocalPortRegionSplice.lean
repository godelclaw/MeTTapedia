import MettapediaFourColor.LocalPortRegionTurn
import MettapediaFourColor.LocalCapExchange

/-!
# Keeping the outside choice at the middle spoke

Write the facial pentagon i j k l m in order. With ij and kl in F,
switch the common edge from ij to kl. The exterior end of the spoke
at m lies across the circuit of m from the short arc jk. Thus the
partner may keep its old choice at that exterior vertex.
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

def Same (H N : SimpleGraph V) (x : V) := ∀ u, H.Adj x u → N.Adj x u

theorem clockwise (e : K.Adj x y) (f : K.Adj y i) (h : around D y x = i) :
    left D ⟨(x,y),e⟩ = left D ⟨(y,i),f⟩ := by
  subst i
  exact (rotated D e.symm).symm

include sphere g in
theorem outside (u : Local.Rim K (around D) i j k l m)
    (t : Partner K F H i j) (apart : ¬ (K \ F).Reachable i j)
    (lm : (K \ F).Adj l m) :
    ¬ (K \ F).Reachable j (around D m i) := by
  have r := around_rho D sphere g
  have e := r.near u.mi
  have rot : around D m (around D m i) = l := (r.corner g u.lm.symm u.rm).2
  have near : Cap.onSide D ⟨(m,l),u.lm.symm⟩ (around D m i) :=
    ⟨m,e.symm,clockwise e.symm u.lm.symm rot⟩
  have far : Cap.onSide D ⟨(l,m),u.lm⟩ j :=
    ⟨k,u.jk,(clockwise u.jk u.kl u.rk).trans (clockwise u.kl u.lm u.rl)⟩
  have avoid : ¬ (K \ F).Reachable m j :=
    fun h => apart ((t.off_arm u.mi.symm (u.step.step.step.step.ik r)).reachable.trans h)
  exact Cap.one_side sphere g t.first lm.symm near far avoid

include sphere g in
theorem protected_step (u : Local.Rim K (around D) i j k l m)
    (t : Partner K F H i j) (apart : ¬ (K \ F).Reachable i j)
    (q : Partner K F M k l) :
    ∃ N, Partner K F N k l ∧ Same H N (around D m i) := by
  have r := around_rho D sphere g
  have lm := (q.rev.off_arm u.lm (u.step.step.ik r).symm)
  have out := outside sphere g u t apart lm
  have b : Cap.Bend K F j i k l m :=
    ⟨t.rev.off_arm u.jk (u.ik r).symm,q.mark.1,t.off_arm u.mi.symm (u.step.step.step.step.ik r),
      lm.symm,(u.step.step.step.ik r).symm,⟨u.step.step.step.step.ik r,u.mi.ne⟩,
      ⟨(u.step.step.ik r).symm,u.lm.ne.symm⟩,(u.ik r).symm,(u.step.ik r).symm⟩
  have h := b.splice g t.rev q
  refine ⟨_,h,?_⟩
  intro v e
  obtain ⟨s,a⟩ := h.second.hit (around D m i)
  have z := Clock.remote g r u
  have off : ¬ Cap.patch K F j i l m (around D m i) := by
    rintro (p|p|p|p)
    · exact out p
    · exact z.1 p
    · exact z.2.2.2.1 p
    exact z.2.2.2.2 p
  have f : H.Adj (around D m i) s := (a.resolve_left fun y => off y.1).2.2
  exact t.second.unique f e ▸ a

end Five

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
