import MettapediaFourColor.LocalPortRegionUndirected

/-!
# Recovering a forward colouring from either end

A ready predecessor gives a forward route even though its edge is
oriented the wrong way. A ready output with any choice of free phases
lifts to an input that keeps the required outside choice.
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


variable {s t : Stage K w} {m : V}

include sphere g in
theorem old_ready (r : Facial D w) (h : Ready K s.old) : Wins D s := by
  by_contra b
  obtain ⟨u,n,d,_⟩ := (losses sphere g r).incoming sphere g r (t := s) b
  rw [d.keep] at h
  exact n ⟨u,.refl,.inl h⟩

include sphere g in
theorem either_way (r : Facial D w) :
    Wins D s ↔ ∃ t, Relation.ReflTransGen (Neighbours D) s t ∧
      (Immediate D t ∨ Ready K t.old) := by
  constructor
  · intro h
    obtain ⟨t,d,a⟩ := (undirected sphere g r).mp h
    exact ⟨t,d,.inl a⟩
  rintro ⟨t,d,u⟩
  have v : Wins D t := u.elim (fun f => ⟨t,.refl,f⟩) (old_ready sphere g r)
  obtain ⟨x,e,k⟩ := (undirected sphere g r).mp v
  exact (undirected sphere g r).mpr ⟨x,d.trans e,k⟩

omit [DecidableEq V] in
include g in
theorem Wins.colour (h : Wins D s) : TaitColorable K := by
  obtain ⟨_,_,a,_,b,f⟩ := h.actual
  exact duet_finish g a b f

omit [DecidableEq V] in
include g in
theorem Wins.improve {z : V → F2} {U : Finset V} (a : Narrow K z U)
    (h : Wins D s) : ∃ t, Better K z t :=
  gain_of_tait g a (h.colour g)

include sphere g in
theorem at_exit (u : Local.Rim K (around D) i j k l m)
    (t : Partner K F H i j) (apart : ¬ (K \ F).Reachable i j)
    (q : Partner K F N k l) (finish : Ready K N) :
    ∃ s : Stage K ![i,j,k,l,m], s.pos = 0 ∧ s.now = F ∧
      Allows D s N ∧ Wins D s := by
  obtain ⟨M,p,h⟩ := Cap.pullback t apart q
  let s : Stage K ![i,j,k,l,m] := ⟨0,M,F,p,N,q⟩
  have a : Allows D s N := ⟨q,retained sphere g u p apart q h⟩
  exact ⟨s,rfl,rfl,a,s,.refl,.inr ⟨N,a,finish⟩⟩

end Five

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
