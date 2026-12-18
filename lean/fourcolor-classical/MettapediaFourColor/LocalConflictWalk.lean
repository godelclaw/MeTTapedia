import MettapediaFourColor.LocalWalk
import MettapediaFourColor.LocalConflictCost

/-!
# Exact cost of one sign transition

The route relation records the joint clashes between two sign fields.  This
module connects that interface to actual matching witnesses: a transition can
be realized inside a prescribed edge region exactly when that region contains
all mandatory clashes.  On finite graphs, the number of such clashes is also
the least number of changed matching edges.
-/

namespace FourColor.Augment.Local

open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type} {G M N : SimpleGraph V} {p q : V → F2}

/-- A route step and an actual matching-witness step have the same possible
regions.  The actual witnesses are constructed jointly by `pad`; their changed
edges are precisely the clashes of the two requirements. -/
theorem fits_actual_iff_route_step (ok : Region V)
    (s : Good G p) (t : Good G q) :
    (∃ M N, State G M p ∧ State G N q ∧ Fits ok (Change M N)) ↔
      Fits ok (Clash (req G p) (req G q)) := by
  constructor
  · rintro ⟨M, N, hm, hn, E, hE, hcontains⟩
    exact ⟨E, hE, fun x y h => hcontains x y (necessary hm hn x y h)⟩
  · rintro ⟨E, hE, hcontains⟩
    refine ⟨pad (req G p) (req G q), pad (req G q) (req G p),
      padded s t, padded t s, E, hE, ?_⟩
    intro x y hchange
    exact hcontains x y (padded_diff (req G p) (req G q) x y hchange)

variable [Fintype V] [DecidableEq V]

/-- The least actual edge-change cost of a sign transition is exactly the
cardinality of its mandatory-conflict set. -/
theorem actual_step_cost_iff (s : Good G p) (t : Good G q) (k : ℕ) :
    (∃ M N, State G M p ∧ State G N q ∧
      (changeEdges M N).card ≤ k) ↔
      (clashEdges (req G p) (req G q)).card ≤ k := by
  constructor
  · rintro ⟨M, N, hm, hn, hcost⟩
    have hsub := clash_subset_change hm hn
    exact (Finset.card_le_card hsub).trans hcost
  · intro hcost
    obtain ⟨M, N, hm, hn, heq, _⟩ := exists_minimum_change s t
    exact ⟨M, N, hm, hn, heq ▸ hcost⟩

end
end FourColor.Augment.Local
