import MettapediaFourColor.ThetaCappedBandInduction

/-!
# A coupled consumer avoiding the earlier wheel and diamond profiles

The first two-row member has 88 vertices. Its geometry is supplied by
the uniform spherical construction. The finite degree checks distinguish
it from a successful example already carrying an even-wheel or standard
short-face diamond degree profile elsewhere. These are profile exclusions,
not assertions that no other previously known reduction could apply.
-/

namespace FourColor.ThetaCappedBandBoundaryConsumer

open SimpleGraph

abbrev V := ThetaCappedBand.Vertex true true 1
abbrev G := ThetaCappedBand.graph true true 1
abbrev rows := ThetaCappedBand.rows true true 1

theorem vertex_count : Fintype.card V = 88 := by decide +kernel

theorem degree_length (v : V) : G.degree v = (ThetaCappedBand.star true true 1 v).length :=
  rows.degree v

theorem degree_domain : ∀ v : V, G.degree v = 5 ∨ G.degree v = 6 ∨ G.degree v = 7 := by
  simp_rw [degree_length]
  decide +kernel

/-- Every degree-six candidate either sees degree seven or has an
isolated degree-five petal, so its pentagons cannot be matched in pairs. -/
theorem no_matched_profile : ∀ v : V, G.degree v = 6 →
    (∃ w : V, G.Adj v w ∧ G.degree w = 7) ∨
    (∃ w : V, G.Adj v w ∧ G.degree w = 5 ∧
      ∀ x : V, G.Adj v x → G.degree x = 5 → ¬ G.Adj w x) := by
  simp_rw [degree_length]
  decide +kernel

/-- The two actual facial flanks of an edge between degree-five/six
vertices cannot both have degree five. This excludes the three usual
diamond degree profiles, rather than just their underlying graph shape. -/
theorem no_short_flanked_profile : ∀ u v : V, G.Adj u v →
    (G.degree u = 5 ∨ G.degree u = 6) → (G.degree v = 5 ∨ G.degree v = 6) →
    ¬ (G.degree (rows.next u v) = 5 ∧ G.degree (rows.prev u v) = 5) := by
  simp_rw [degree_length]
  decide +kernel

/-- This actual consumer uses the whole constructive two-step chain,
including the uniform terminal field and both native reductions. -/
theorem coloured : Nonempty (G.Coloring Color) := by
  obtain ⟨full,_⟩ := ThetaCappedBand.supplied_constructive_chain 1
  exact ⟨full⟩

end FourColor.ThetaCappedBandBoundaryConsumer
