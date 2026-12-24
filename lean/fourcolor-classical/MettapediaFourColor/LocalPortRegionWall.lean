import MettapediaFourColor.LocalPortRegionFork
import MettapediaFourColor.LocalBeltSupply
import Mettapedia.GraphTheory.FourColor.CyclicFiveBoundary

/-!
# A separator common to all partners

For a fixed mark, failure even after pooling is equivalent to a cut
taken by every partner. This can be read from just one partner. Every
cut edge is forced on the two marked circuits or is the mark itself.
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

structure Common (K F : SimpleGraph V) (x y : V) (S : V → Prop) : Prop where
  inside : S x
  outside : ¬ S y
  takes : ∀ ⦃H i j⦄, Partner K F H x y → K.Adj i j → S i → ¬ S j → H.Adj i j

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Common.rev (h : Common K F x y S) : Common K F y x (fun v => ¬ S v) :=
  ⟨h.outside,not_not.mpr h.inside,fun _ _ _ q e s t =>
    (h.takes q.rev e.symm (not_not.mp t) s).symm⟩

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Common.closed (h : Common K F x y S) (q : Partner K F H x y)
    (a : S i) (e : (K \ H).Adj i j) : S j :=
  Classical.byContradiction fun b => e.2 (h.takes q e.1 a b)

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Common.blocks (h : Common K F x y S) :
    ¬ (Bank.pooled K F x y).Reachable x y := by
  intro path
  apply h.outside
  rw [reachable_iff_reflTransGen] at path
  suffices ∀ v, Relation.ReflTransGen (Bank.pooled K F x y).Adj x v → S v from this _ path
  intro v t
  induction t with
  | refl => exact h.inside
  | tail _ a ih =>
    obtain ⟨_,q,e⟩ := a
    exact h.closed q ih e

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem blocked_iff : ¬ (Bank.pooled K F x y).Reachable x y ↔
    ∃ S, Common K F x y S := by
  refine ⟨fun h => ⟨(Bank.pooled K F x y).Reachable x,.refl _,h,?_⟩,
    fun ⟨_,a⟩ => a.blocks⟩
  intro H i j q e a b
  by_contra off
  exact b (a.trans (show (Bank.pooled K F x y).Adj i j from ⟨H,q,e,off⟩).reachable)

omit [DecidableEq V] in
include g in
theorem forced_iff (q : Partner K F H x y) (a : S x) (b : ¬ S y) :
    Common K F x y S ↔ ∀ i j, K.Adj i j → S i → ¬ S j →
      H.Adj i j ∧ Belt.either K F x y i ∧ Belt.either K F x y j := by
  constructor
  · intro h i j e s t
    have support {i j} (u : K.Adj i j) (v : S i) (w : ¬ S j) :
        Belt.either K F x y i ∧ Belt.either K F x y j := by
      constructor
      · by_contra n
        obtain ⟨M,p,_,off⟩ := (Bank.pooled_edge g q).mpr (.inr ⟨u,n⟩)
        exact off (h.takes p u v w)
      by_contra n
      obtain ⟨M,p,_,off⟩ := (Bank.pooled_edge g q).mpr (.inr ⟨u.symm,n⟩)
      exact off (h.takes p u v w).symm
    exact ⟨h.takes q e s t,support e s t⟩
  exact fun z => ⟨a,b,fun _ _ _ p e s t =>
    Five.forced g q p (z _ _ e s t).2.1 (z _ _ e s t).1⟩

include sphere g in
theorem facial_iff (q : Partner K F H d.fst d.snd) (f : Bank.Facial D F d) :
    (∃ S, Common K F d.fst d.snd S) ↔
      ¬ ∃ N, Partner K F N d.fst d.snd ∧ Ready K N := by
  rw [← blocked_iff, Bank.pooled_iff sphere g (f.separate sphere g q.first q.mark.1) ⟨_,q⟩]

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
