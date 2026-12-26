import MettapediaFourColor.LocalPortBarrierForce

/-!
# The omitted edge at every surviving vertex

Lift the matching without identifying any vertices. At a neighbour of
the marked pair we omit its edge to that pair. At the two remaining
rim vertices we omit their common edge. Everywhere else the omitted
edge is determined by the one exterior matching.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)
variable {M : SimpleGraph V}

structure Exterior (K M : SimpleGraph V) (w : Fin 6 ↪ V) [DecidableRel K.Adj] : Prop
    extends PairingChange K M where
  out : ∀ ⦃i j⦄, M.Adj i j → i ∉ patch K w
  meet : ∀ i, i ∉ patch K w → ∃ j, M.Adj i j

structure OutsidePair (K M : SimpleGraph V) (W : Finset V) : Prop
    extends PairingChange K M where
  out : ∀ ⦃i j⦄, M.Adj i j → i ∉ W
  meet : ∀ i, i ∉ W → ∃ j, M.Adj i j

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Covered.lift_pair (m : Covered K W) : ∃ M, OutsidePair K M W := by
  obtain ⟨H,h⟩ := m
  let e : {a : V // a ∉ W} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨H.spanningCoe.map e,⟨⟨?_,?_⟩,?_,?_⟩⟩
  · intro i j a
    obtain ⟨p,q,d,rfl,rfl⟩ := (map_adj _ _ _ _).mp a
    exact H.adj_sub d
  · intro i j k a b
    obtain ⟨p,q,d,rfl,rfl⟩ := (map_adj _ _ _ _).mp a
    obtain ⟨p',r,f,t,rfl⟩ := (map_adj _ _ _ _).mp b
    have := e.injective t
    subst p'
    exact congrArg e (h.1.eq_of_adj_left d f)
  · intro i j a
    obtain ⟨p,q,_,rfl,rfl⟩ := (map_adj _ _ _ _).mp a
    exact p.property
  intro i hi
  obtain ⟨q,a,_⟩ := (Subgraph.isPerfectMatching_iff.mp h) ⟨i,hi⟩
  exact ⟨e q,(map_adj _ _ _ _).mpr ⟨⟨i,hi⟩,q,a,rfl,rfl⟩⟩

theorem lift_matching (m : Covered K (patch K w)) : ∃ M, Exterior K M w := by
  obtain ⟨M,h⟩ := m.lift_pair
  exact ⟨M,h.toPairingChange,h.out,h.meet⟩

def crosses (w : Fin 6 ↪ V) (i j : V) :=
  (i = w 2 ∧ j = w 3) ∨ (i = w 3 ∧ j = w 2)

def omitted (M : SimpleGraph V) (w : Fin 6 ↪ V) (i j : V) :=
  j ∈ ends w ∨ crosses w i j ∨ M.Adj i j

include g in
theorem Exterior.one (m : Exterior K M w) (h : Hex K w) :
    ∃! y, K.Adj x y ∧ omitted M w x y := by
  have far := h.remote g
  have near_of {y} (e : K.Adj x y) (t : y ∈ ends w) : x ∈ near K w := by
    rcases mem_ends.mp t with rfl|rfl
    · exact mem_near.mpr (.inl e.symm)
    · exact mem_near.mpr (.inr e.symm)
  by_cases a : x ∈ near K w
  · obtain ⟨y,e,t⟩ : ∃ y, K.Adj x y ∧ y ∈ ends w := by
      rcases mem_near.mp a with l|l
      · exact ⟨_,l.symm,mem_ends.mpr (.inl rfl)⟩
      · exact ⟨_,l.symm,mem_ends.mpr (.inr rfl)⟩
    refine ⟨y,⟨e,.inl t⟩,?_⟩
    rintro z ⟨l,u|c|f⟩
    · rcases mem_ends.mp u with rfl|rfl <;> rcases mem_ends.mp t with rfl|rfl
      · rfl
      · exact (g.triangle h.yx l.symm e).elim
      · exact (g.triangle h.yx e.symm l).elim
      · rfl
    · rcases c with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact (far.1 a).elim
      · exact (far.2 a).elim
    exact (m.out f (mem_patch.mpr (.inr (.inr a)))).elim
  by_cases b : x = w 2
  · subst x
    refine ⟨_,⟨h.bc,.inr (.inl (.inl ⟨rfl,rfl⟩))⟩,?_⟩
    rintro j ⟨e,t|c|f⟩
    · exact (a (near_of e t)).elim
    · exact c.elim (fun v => v.2) (fun v => (h.bc.ne v.1).elim)
    exact (m.out f (h.rim _)).elim
  by_cases c : x = w 3
  · subst x
    refine ⟨_,⟨h.bc.symm,.inr (.inl (.inr ⟨rfl,rfl⟩))⟩,?_⟩
    rintro j ⟨e,t|q|f⟩
    · exact (a (near_of e t)).elim
    · exact q.elim (fun v => (b v.1).elim) (fun v => v.2)
    exact (m.out f (h.rim _)).elim
  obtain ⟨j,e⟩ := m.meet x (by simp only [mem_patch,b,c,a,or_self,not_false_eq_true])
  refine ⟨j,⟨m.sub e,.inr (.inr e)⟩,?_⟩
  rintro k ⟨l,t|q|f⟩
  · exact (a (near_of l t)).elim
  · exact q.elim (fun v => (b v.1).elim) (fun v => (c v.1).elim)
  exact m.unique f e

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
