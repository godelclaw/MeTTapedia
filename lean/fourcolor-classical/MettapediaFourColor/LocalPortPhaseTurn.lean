import MettapediaFourColor.LocalPortPhaseParity

/-!
# Rejoining the ends of an alternating exchange

Use an alternating family of circuits to change a perfect matching.
A single common return loop through the changed vertices suffices
when the exchange removes the shared edge. More generally, only
the two ends of each new shared edge need a common component.
The joining walks can overlap.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {K M N : SimpleGraph V} {a b : Ink} {f h t : Sym2 V → Ink}
  {x y : V}

variable {F H C : SimpleGraph V}

/-- At each vertex touched by the circuits, the old edge is on a
circuit and exactly one other edge of the circuits is available. -/
structure Alternates (K F C : SimpleGraph V) : Prop where
  sub : C ≤ K
  old : ∀ ⦃i j k⦄, C.Adj i j → F.Adj i k → C.Adj i k
  fresh : ∀ ⦃i j⦄, C.Adj i j → ∃ k, (C \ F).Adj i k
  unique : ∀ ⦃i j k⦄, (C \ F).Adj i j → (C \ F).Adj i k → j = k

def exchange (F C : SimpleGraph V) := (F \ C) ⊔ (C \ F)

theorem Alternates.full (u : Alternates K F C) (m : Local.Full K F) :
    Local.Full K (exchange F C) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j e
    rcases e with p|p
    · exact m.sub p.1
    exact u.sub p.1
  · intro i j k e f
    rcases e with p|p <;> rcases f with q|q
    · exact m.unique p.1 q.1
    · exact (p.2 (u.old q.1 p.1)).elim
    · exact (q.2 (u.old p.1 q.1)).elim
    · exact u.unique p q
  intro i
  obtain ⟨j,e⟩ := m.hit i
  by_cases h : C.Adj i j
  · obtain ⟨k,w⟩ := u.fresh h
    exact ⟨k,.inr w⟩
  exact ⟨j,.inl ⟨e,h⟩⟩

variable [Fintype V] [DecidableRel K.Adj]

theorem rejoin (g : Geometry K) (m : Local.Full K M) (h : Local.Full K H)
    (join : ∀ ⦃i j⦄, M.Adj i j → H.Adj i j → (K \ M).Reachable i j) :
    Ready K M := by
  apply (even_complement g m (a := (1,0)) (b := (0,1))
    (by decide) (by decide) (by decide)).mpr
  apply (balance_order (b := (0,1)) (by decide)).mpr
  intro v
  let S := (K \ M).Reachable v
  have paired : ∀ i, S i → ∃ j, H.Adj i j ∧ S j := by
    intro i p
    obtain ⟨j,e⟩ := h.hit i
    refine ⟨j,e,p.trans ?_⟩
    by_cases q : M.Adj i j
    · exact join q e
    exact (show (K \ M).Adj i j from ⟨h.sub e,q⟩).reachable
  have w := weight_pair h.toPairingChange S paired
  rw [Local.weight,Finset.sum_const] at w
  have two (n : ℕ) (zero : n • (1 : F2) = 0) : Even n := by
    rcases Nat.even_or_odd n with e|e
    · exact e
    obtain ⟨k,rfl⟩ := e
    simp [two_mul] at zero
  convert two _ w using 2
  ext i
  simp [S]

theorem Alternates.ready (u : Alternates K F C) (g : Geometry K)
    (p : Partner K F H x y) (mark : C.Adj x y)
    (join : ∀ ⦃i j⦄, C.Adj i j → H.Adj i j → (K \ exchange F C).Reachable i j) :
    Ready K (exchange F C) := by
  refine rejoin g (u.full p.first) p.second ?_
  intro i j e h
  rcases e with q|q
  · have eq := (p.shared i j).mp ⟨q.1,h⟩
    exact (q.2 (show s(i,j) ∈ C.edgeSet from eq.symm ▸ (show s(x,y) ∈ C.edgeSet from mark))).elim
  exact join q.1 h

theorem Alternates.joined (u : Alternates K F C) (g : Geometry K)
    (p : Partner K F H x y) (mark : C.Adj x y)
    (loop : ∀ ⦃i j⦄, C.Adj i j → (K \ exchange F C).Reachable x i) :
    Ready K (exchange F C) :=
  u.ready g p mark fun _ _ e _ => (loop e).symm.trans (loop e.symm)

theorem Alternates.gain (u : Alternates K F C) (g : Geometry K)
    (p : Partner K F H x y) (mark : C.Adj x y)
    (join : ∀ ⦃i j⦄, C.Adj i j → H.Adj i j → (K \ exchange F C).Reachable i j)
    {z : V → F2} {D : Finset V} (state : Narrow K z D) :
    ∃ t, Better K z t := by
  obtain ⟨m,_,n,off⟩ := u.ready g p mark join
  exact gain_of_tait g state (duet_finish g m n off)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase
