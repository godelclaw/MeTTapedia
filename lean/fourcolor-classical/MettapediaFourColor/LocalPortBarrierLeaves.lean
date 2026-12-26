import MettapediaFourColor.LocalPortBarrierCrossing
import MettapediaFourColor.LocalPortBridgeChoice
import MettapediaFourColor.LocalCapLeaves

/-!
# Changing the uncovered set along a whole alternating path

The graph of changes has degree at most two. Its leaves are exactly
the vertices covered once. Starting at such a vertex switches the
coverage at precisely two places, with actual partners everywhere.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Bridge
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {K M N : SimpleGraph V} {A B C S W : Finset V}
  {x y i j k l : V}

theorem OutsidePair.hit (h : OutsidePair K M A) : (∃ j, M.Adj i j) ↔ i ∉ A :=
  ⟨by rintro ⟨_,e⟩; exact h.out e,h.meet _⟩

theorem OutsidePair.combine (a : OutsidePair K M A) (b : OutsidePair K N B)
    {P : V → Prop} (d : Bridge.Closed M N P)
    (test : ∀ i, i ∈ C ↔ if P i then i ∈ B else i ∈ A) :
    OutsidePair K (Cut.sew P N M) C := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i j e
    rw [d.incidence] at e
    split at e
    · exact b.sub e
    exact a.sub e
  · intro i j k p q
    rw [d.incidence] at p q
    split at p <;> rename_i l
    · rw [ite_eq_left l] at q
      exact b.unique p q
    rw [ite_eq_right l] at q
    exact a.unique p q
  · intro i j e
    rw [d.incidence] at e
    rw [test]
    split at e <;> rename_i l
    · rw [ite_eq_left l]
      exact b.out e
    rw [ite_eq_right l]
    exact a.out e
  intro i h
  rw [test] at h
  simp only [d.incidence]
  split at h <;> rename_i l
  · simpa only [l,↓reduceIte] using b.meet i h
  simpa only [l,↓reduceIte] using a.meet i h

variable [Fintype V]
attribute [local instance 2100] Subtype.fintype

theorem leaf_left (a : OutsidePair K M A) (b : OutsidePair K N B)
    (p : i ∉ A) (q : i ∈ B) : (diff M N).degree i = 1 := by
  obtain ⟨t,e⟩ := a.meet i p
  apply degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨t,.inl ⟨e,fun f => b.out f q⟩,?_⟩
  intro j u
  rcases u with h|h
  · exact a.unique h.1 e
  exact (b.out h.1 q).elim

theorem leaf_right (a : OutsidePair K M A) (b : OutsidePair K N B)
    (p : i ∈ A) (q : i ∉ B) : (diff M N).degree i = 1 := by
  obtain ⟨t,e⟩ := b.meet i q
  apply degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨t,.inr ⟨e,fun f => a.out f p⟩,?_⟩
  intro j u
  rcases u with h|h
  · exact (a.out h.1 p).elim
  exact b.unique h.1 e

theorem leaf_source (a : OutsidePair K M A) (b : OutsidePair K N B)
    (d : (diff M N).degree i = 1) : ¬ (i ∈ A ↔ i ∈ B) := by
  intro eq
  obtain ⟨j,e,h⟩ := degree_eq_one_iff_existsUnique_adj.mp d
  change ∀ k, (diff M N).Adj i k → k = j at h
  rcases e with e|e
  · obtain ⟨k,q⟩ := b.meet i (mt eq.mpr (a.out e.1))
    have no : k ≠ j := fun t => e.2 (t ▸ q)
    exact no (h _ (.inr ⟨q,fun m => no (a.unique m e.1)⟩))
  obtain ⟨k,q⟩ := a.meet i (mt eq.mp (b.out e.1))
  have no : k ≠ j := fun t => e.2 (t ▸ q)
  exact no (h _ (.inl ⟨q,fun m => no (b.unique m e.1)⟩))

theorem change_cap (a : OutsidePair K M A) (b : OutsidePair K N B)
    (i : V) : (diff M N).degree i ≤ 2 := by
  classical
  have one (H : SimpleGraph V) (q : PairingChange K H) : (H.neighborFinset i).card ≤ 1 :=
    Finset.card_le_one.mpr fun _ m _ n =>
      q.unique ((mem_neighborFinset _ _ _).mp m) ((mem_neighborFinset _ _ _).mp n)
  have h : (diff M N).neighborFinset i ⊆ M.neighborFinset i ∪ N.neighborFinset i := by
    intro j e
    rw [mem_neighborFinset] at e
    simp only [Finset.mem_union,mem_neighborFinset]
    exact e.imp And.left And.left
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (one _ a.toPairingChange) (one _ b.toPairingChange)))

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
