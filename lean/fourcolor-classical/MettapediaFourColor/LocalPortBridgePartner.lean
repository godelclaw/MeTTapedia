import MettapediaFourColor.LocalPortBridgeCycle

/-!
# An actual partner pair supplies an even starting cover

The symmetric difference drops the one common edge. Both endpoints
become isolated. Each other vertex sees one edge of each matching, so
each component away from the deleted endpoints has even cardinality.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation Barrier
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} {K A B C L F H : SimpleGraph V} {w : Fin 6 ↪ V}
  {S T : V → Prop} {x y i j k : V}

theorem isolated (p : Partner K F H x y) (e : (diff F H).Adj x j) : False := by
  rcases e with l|r
  · exact l.2 ((p.first.unique l.1 p.mark.1).symm ▸ p.mark.2)
  exact r.2 ((p.second.unique r.1 p.mark.2).symm ▸ p.mark.1)

theorem endpoints (p : Partner K F H x y) (a : (F ⊔ H).Adj i j)
    (u : i ≠ x) (v : i ≠ y) : (diff F H).Adj i j :=
  a.elim (fun f => .inl ⟨f,(p.off_other f u v).2⟩)
    (fun h => .inr ⟨h,(p.symm.off_other h u v).2⟩)

variable [Fintype V]

theorem even_of_pair (h : PairingChange K F)
    (pairs : ∀ j, A.Reachable i j → ∃ k, F.Adj j k ∧ A.Reachable i k) :
    EvenAt A i := by
  rw [weight_even]
  have t := weight_pair h (A.Reachable i) pairs
  unfold Local.weight at t
  convert t using 1
  congr 2

theorem degrees (p : Partner K F H x y) (i : V) :
    (diff F H).degree i = if i = x ∨ i = y then 0 else 2 := by
  split
  next h =>
    refine Nat.eq_zero_of_not_pos fun pos => ?_
    obtain ⟨j,e⟩ := (degree_pos_iff_exists_adj _ _).mp pos
    rcases h with rfl|rfl
    · exact isolated p e
    exact isolated p.rev e
  next h =>
    obtain ⟨u,v⟩ := not_or.mp h
    obtain ⟨j,a⟩ := p.first.hit i
    obtain ⟨k,b⟩ := p.second.hit i
    have ne : j ≠ k := fun e => (p.off_other a u v).2 (e.symm ▸ b)
    have eq : (diff F H).neighborFinset i = {j,k} := by
      ext l
      rw [mem_neighborFinset,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro (t|t)
        · exact .inl (p.first.unique t.1 a)
        exact .inr (p.second.unique t.1 b)
      rintro (rfl|rfl)
      · exact endpoints p (.inl a) u v
      exact endpoints p (.inr b) u v
    rw [← card_neighborFinset_eq_degree,eq,Finset.card_pair ne]

theorem initial_even (p : Partner K F H x y) (u : i ≠ x) (v : i ≠ y) :
    EvenAt (diff F H) i := by
  apply even_of_pair p.first.toPairingChange
  intro j r
  have off : j ≠ x ∧ j ≠ y := by
    rw [reachable_iff_reflTransGen] at r
    rcases Relation.ReflTransGen.cases_tail r with q|⟨k,_,e⟩
    · subst j
      exact ⟨u,v⟩
    exact ⟨fun h => isolated p (h ▸ e.symm),fun h => isolated p.rev (h ▸ e.symm)⟩
  obtain ⟨k,e⟩ := p.first.hit j
  exact ⟨k,e,r.trans (endpoints p (.inl e) off.1 off.2).reachable⟩

variable [DecidableRel K.Adj] (g : Geometry K)

include g in
theorem initial (h : Hex K w) (p : Partner K F H (w 0) (w 5)) : Cover K (diff F H) w := by
  refine ⟨fun _ _ t => t.elim (fun e => p.first.sub e.1) (fun e => p.second.sub e.1),
    degrees p,?_,?_⟩
  · have e := Cut.next_in p g h.xa h.ab (neq w (by decide)) (neq w (by decide))
    exact endpoints p e (neq w (by decide)) (neq w (by decide))
  have e := Cut.next_in p.rev g h.dy.symm h.cd.symm (neq w (by decide)) (neq w (by decide))
  exact (endpoints p e (neq w (by decide)) (neq w (by decide))).symm

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
