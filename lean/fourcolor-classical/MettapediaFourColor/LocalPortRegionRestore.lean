import MettapediaFourColor.LocalPortRegionRun
import MettapediaFourColor.LocalPhaseTransfer

/-!
# Moving a mark without losing any independent phase

Fix a perfect matching F. When the ends of its mark lie on different
complementary circuits, every possible mark joins the same two circuits.
On them the new partner is forced. Elsewhere we can copy the old partner
exactly. Changing the mark back recovers the entire graph.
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


open Cap Partner

omit [DecidableEq V] in
include g in
theorem forced (p : Partner K F H x y) (q : Partner K F N x y)
    {u v} (h : Belt.either K F x y u) (e : H.Adj u v) : N.Adj u v := by
  by_contra off
  have a := p.compatible_of_avoid g q (show K \ N ≤ K \ N from le_rfl)
  have f : (K \ N).Adj u v := ⟨p.second.sub e,off⟩
  rcases h with c|c
  · exact a.1 ⟨u,v,f,e,c.symm⟩
  exact a.2.1 ⟨u,v,f,e,c.symm⟩

omit [DecidableEq V] in
include g in
theorem recover (p : Partner K F H x y) (q : Partner K F N x y)
    (h : SameFree K F H N x y) : H = N := by
  ext u v
  by_cases d : Belt.either K F x y u
  · exact ⟨forced g p q d,forced g q p d⟩
  exact h u v d

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem apart_at [Finite V] (p : Partner K F H x y) (apart : ¬ (K \ F).Reachable x y)
    (q : Partner K F N i j) : ¬ (K \ F).Reachable i j := by
  rcases (p.link apart q).2 with ⟨a,b⟩|⟨a,b⟩
  · exact fun h => apart (a.trans (h.trans b.symm))
  exact fun h => apart (a.trans (h.symm.trans b.symm))

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem reverse_copy [Finite V] (p : Partner K F H x y) (apart : ¬ (K \ F).Reachable x y)
    (q : Partner K F N i j) (h : SameFree K F H N x y) : SameFree K F N H i j :=
  fun u v d => (h u v (mt (same_region p apart q u).mpr d)).symm

omit [DecidableEq V] in
include g in
theorem restore (p : Partner K F H x y) (apart : ¬ (K \ F).Reachable x y)
    (s : Site K F i j) : ∃! N, Partner K F N i j ∧ SameFree K F H N x y := by
  obtain ⟨M,q⟩ := s
  have a := apart_at p apart q
  obtain ⟨N,r,k⟩ := pullback q a p
  have h := reverse_copy r a p k
  refine ⟨_,⟨r,h⟩,?_⟩
  rintro T ⟨t,c⟩
  apply recover g t r
  intro u v d
  have e := mt (same_region p apart q u).mpr d
  exact (c u v e).symm.trans (h u v e)

variable {m : V}

include sphere g in
theorem retained (u : Local.Rim K (around D) i j k l m)
    (t : Partner K F H i j) (apart : ¬ (K \ F).Reachable i j)
    (q : Partner K F N k l) (h : SameFree K F H N i j) :
    Same H N (around D m i) := by
  intro v e
  by_cases b : Belt.either K F i j (around D m i)
  · obtain ⟨_,r,s⟩ := protected_step sphere g u t apart q
    exact forced g r q ((same_region t apart q _).mpr b) (s v e)
  exact (h _ _ b).mp e

end Five

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
