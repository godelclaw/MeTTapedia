import MettapediaFourColor.LocalConflict

/-!
# Exact cost of reconciling two mandatory-edge systems

For two sign fields, every edge on which their mandatory partners clash
must change in any pair of compatible matching witnesses.  The canonical
two padded witnesses change exactly those edges, so this lower bound is
attained.
-/
namespace FourColor.Augment.Local

open SimpleGraph Mettapedia.GraphTheory.FourColor

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V]
  {G M N A B : SimpleGraph V} {p q : V → F2} {x y : V}

/-- The edge identities on which two matching witnesses differ. -/
def changeEdges (M N : SimpleGraph V) : Finset (Sym2 V) :=
  (M.edgeFinset \ N.edgeFinset) ∪ (N.edgeFinset \ M.edgeFinset)

/-- All unordered edge identities on the finite vertex type. -/
def allPairs (V : Type) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.image (fun e : V × V => s(e.1, e.2))

/-- Mandatory-edge conflicts, represented once as unordered edge identities. -/
noncomputable def clashEdges (A B : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact (allPairs V).filter
    (fun e => ∃ x y, e = s(x, y) ∧ Clash A B x y)

theorem change_iff_mem_changeEdges (M N : SimpleGraph V) (x y : V) :
    Change M N x y ↔ s(x, y) ∈ changeEdges M N := by
  simp [changeEdges, Change, mem_edgeFinset, Finset.mem_union, Finset.mem_sdiff]

theorem mem_changeEdges_iff (M N : SimpleGraph V) (e : Sym2 V) :
    e ∈ changeEdges M N ↔ ∃ x y, e = s(x, y) ∧ Change M N x y := by
  obtain ⟨x, y⟩ := e
  constructor
  · intro h
    exact ⟨x, y, rfl, (change_iff_mem_changeEdges M N x y).2 (by simpa using h)⟩
  · rintro ⟨a, b, he, h⟩
    rw [he]
    exact (change_iff_mem_changeEdges M N a b).1 h

/-- Every unavoidable mandatory-edge conflict appears in the actual witness
change. -/
theorem clash_subset_change (s : State G M p) (t : State G N q) :
    clashEdges (req G p) (req G q) ⊆ changeEdges M N := by
  classical
  intro e he
  change e ∈ (allPairs V).filter
    (fun z => ∃ a b, z = s(a, b) ∧ Clash (req G p) (req G q) a b) at he
  obtain ⟨_, ⟨x, y, heq, hclash⟩⟩ := Finset.mem_filter.mp he
  rw [heq]
  exact (change_iff_mem_changeEdges M N x y).mp (necessary s t x y hclash)

set_option maxHeartbeats 500000 in
-- The quotient-coded edge witnesses require normalization across `Sym2` representatives.
/-- The canonical padded witnesses change no edge except a mandatory-edge
conflict. -/
theorem canonical_change_subset_clash :
    changeEdges (pad (req G p) (req G q)) (pad (req G q) (req G p)) ⊆
      clashEdges (req G p) (req G q) := by
  classical
  intro e he
  obtain ⟨x, y, heq, hchange⟩ := mem_changeEdges_iff _ _ e |>.mp he
  have hclash := padded_diff (req G p) (req G q) x y hchange
  rw [heq]
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩,
      ⟨x, y, rfl, hclash⟩⟩

/-- One pair of legal matching witnesses realizes exactly the conflict set. -/
theorem canonical_change_eq_clash (s : Good G p) (t : Good G q) :
    changeEdges (pad (req G p) (req G q)) (pad (req G q) (req G p)) =
      clashEdges (req G p) (req G q) := by
  classical
  apply Finset.Subset.antisymm
  · exact canonical_change_subset_clash
  · exact clash_subset_change (padded s t) (padded t s)

/-- The canonical witnesses attain the minimum possible number of changed
matching edges among all simultaneous witnesses for the two sign fields. -/
theorem exists_minimum_change (s : Good G p) (t : Good G q) :
    ∃ M₀ N₀, State G M₀ p ∧ State G N₀ q ∧
      (changeEdges M₀ N₀).card = (clashEdges (req G p) (req G q)).card ∧
      ∀ M N, State G M p → State G N q →
        (changeEdges M₀ N₀).card ≤ (changeEdges M N).card := by
  classical
  refine ⟨pad (req G p) (req G q), pad (req G q) (req G p),
    padded s t, padded t s, ?_, ?_⟩
  · exact congrArg Finset.card (canonical_change_eq_clash s t)
  · intro M N hm hn
    calc
      (changeEdges (pad (req G p) (req G q))
          (pad (req G q) (req G p))).card
          = (clashEdges (req G p) (req G q)).card :=
            congrArg Finset.card (canonical_change_eq_clash s t)
      _ ≤ (changeEdges M N).card :=
        Finset.card_le_card (clash_subset_change hm hn)

end
end FourColor.Augment.Local
