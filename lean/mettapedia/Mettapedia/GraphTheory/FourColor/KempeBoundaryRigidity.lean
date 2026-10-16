import Mettapedia.GraphTheory.FourColor.KempeJunctionCutParity

/-! # Colour rigidity behind a spanning bichromatic boundary

At a vertex of a whole red/blue component, fixing that component fixes the
third incident edge by the cubic Kirchhoff equation. Consequently a patch
whose edges all touch the component has no alternative proper Tait field
with the same boundary and exterior. The statement permits arbitrary
recolouring histories; it is an endpoint uniqueness law, not an exchange
or a successful-repair theorem.
-/

namespace Mettapedia.GraphTheory.FourColor.KempeBoundaryRigidity

open scoped BigOperators

noncomputable section
set_option autoImplicit false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E)

/-- Fixing the two component edges at a vertex fixes its third edge.
The component is the actual maximal component of the original field. -/
theorem edge_fixed_at_component_vertex
    (cubic : RS.IsCubic) (C D : RS.EdgeColoring Color)
    (taitC : RS.IsTaitEdgeColoring C) (taitD : RS.IsTaitEdgeColoring D)
    (K : (C.bicoloredSubgraph red blue).ConnectedComponent)
    (fixed : ∀ e ∈ C.kempeComponentSet red blue K, D e = C e)
    {v : V} (onBoundary : v ∈ KempeJunctionCutParity.vertices RS C red blue K)
    {e : E} (incident : v ∈ RS.endpoints e) : D e = C e := by
  classical
  by_cases inside : e ∈ C.kempeComponentSet red blue K
  · exact fixed e inside
  have inactive : ¬ (C e = red ∨ C e = blue) :=
    fun h => inside (KempeJunctionCutParity.incident_active_mem RS C red blue K onBoundary incident h)
  have purpleEdge : C e = purple := by
    rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero (C e) (taitC e) with h | h | h
    · exact (inactive (.inl h)).elim
    · exact (inactive (.inr h)).elim
    · exact h
  have atVertex := (RS.mem_endpoints_iff_mem_incidentEdges).mp incident
  have sameOthers : ∀ f ∈ (RS.incidentEdges v).erase e, D f = C f := by
    intro f hf
    obtain ⟨different,atF⟩ := Finset.mem_erase.mp hf
    have other : C f ≠ purple := by
      rw [← purpleEdge]
      exact C.valid (RS.edgeAdjacencyGraph_adj_of_mem_incidentEdges different atF atVertex)
    have active : C f = red ∨ C f = blue := by
      rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero (C f) (taitC f) with h | h | h
      · exact .inl h
      · exact .inr h
      · exact (other h).elim
    exact fixed f (KempeJunctionCutParity.incident_active_mem RS C red blue K
      onBoundary ((RS.mem_endpoints_iff_mem_incidentEdges).mpr atF) active)
  have sums : (∑ f ∈ (RS.incidentEdges v).erase e, D f) =
      ∑ f ∈ (RS.incidentEdges v).erase e, C f := Finset.sum_congr rfl sameOthers
  have oldSum := RS.vertexColorSum_eq_zero_of_isCubic_of_isTaitEdgeColoring cubic C taitC v
  have nextSum := RS.vertexColorSum_eq_zero_of_isCubic_of_isTaitEdgeColoring cubic D taitD v
  unfold RotationSystem.vertexColorSum at oldSum nextSum
  have oldDecomp := Finset.sum_erase_add (RS.incidentEdges v) (fun f => C f) atVertex
  have nextDecomp := Finset.sum_erase_add (RS.incidentEdges v) (fun f => D f) atVertex
  rw [← oldDecomp] at oldSum
  rw [← nextDecomp,sums] at nextSum
  exact add_left_cancel (nextSum.trans oldSum.symm)

/-- A boundary-spanned patch has no nonidentity recolouring fixing both
its boundary component and every edge outside the patch. No history bound
or preferred sequence of colour pairs is needed. -/
theorem patch_field_unique
    (cubic : RS.IsCubic) (C D : RS.EdgeColoring Color)
    (taitC : RS.IsTaitEdgeColoring C) (taitD : RS.IsTaitEdgeColoring D)
    (K : (C.bicoloredSubgraph red blue).ConnectedComponent) (patch : Finset E)
    (spanning : ∀ e ∈ patch, ∃ v ∈ RS.endpoints e,
      v ∈ KempeJunctionCutParity.vertices RS C red blue K)
    (fixedBoundary : ∀ e ∈ C.kempeComponentSet red blue K, D e = C e)
    (fixedOutside : ∀ e, e ∉ patch → D e = C e) : D = C := by
  apply DFunLike.ext
  intro e
  by_cases inside : e ∈ patch
  · obtain ⟨v,incident,onBoundary⟩ := spanning e inside
    exact edge_fixed_at_component_vertex RS cubic C D taitC taitD K fixedBoundary onBoundary incident
  · exact fixedOutside e inside

end
end Mettapedia.GraphTheory.FourColor.KempeBoundaryRigidity
