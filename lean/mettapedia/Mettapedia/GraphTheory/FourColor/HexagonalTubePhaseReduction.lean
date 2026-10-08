import Mettapedia.GraphTheory.FourColor.ZigzagTubePhaseReduction
import Mettapedia.GraphTheory.FourColor.HexagonalTubeTwistReduction

/-!
# Two successive reductions of an actual embedded corridor

Recognizing one literal long tube determines both smaller maps. The second
operation acts on the first smaller map with its shifted right attachment.
Its class data is derived from the first operation. Every final colouring
is lifted through a common intermediate colouring to the original map,
with the entire actual exterior retained.

This consumer assumes the long embedding. Supply from facial observations
and recognition after a local two-row deletion are separate obligations.
-/

namespace Mettapedia.GraphTheory.FourColor.TubeSlab.SlabOf

open GoertzelV24OpenTangleComposition SerialTangleSmallCutTransfer
open GoertzelV24TwoEdgeCutMinimality GoertzelV24VertexSideReassembly
open GoertzelV24CompositeSeamMultigraph ZigzagRing

noncomputable section
universe u
attribute [local instance] Classical.propDecidable tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false
variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {RS : RotationSystem.{u,u,u} V E} {inner : V → Prop} {k n : ℕ} [NeZero k]
  (S : SlabOf RS (tube k ((n + 2) + 2)).data inner)

abbrev firstShortening := phaseClosed k S.exterior S.outsideBoundaryEquiv.symm 1 (n + 2)
abbrev secondShortening := phaseClosed k S.exterior S.outsideBoundaryEquiv.symm (1 + 1) n

/-- The second smaller map inherits its class from the original and first map. -/
theorem successive_reductions (hk : 2 ≤ k) (hS : S.RotationCompatible)
    (ambient : BridgelessSphericalCubicMapData RS) :
    BridgelessSphericalCubicMapData S.firstShortening ∧
      BridgelessSphericalCubicMapData S.secondShortening ∧
      Fintype.card ({v : V // S.outsideKeep v} ⊕ (tube k n).V) <
        Fintype.card ({v : V // S.outsideKeep v} ⊕ (tube k (n + 2)).V) ∧
      Fintype.card ({v : V // S.outsideKeep v} ⊕ (tube k (n + 2)).V) < Fintype.card V := by
  have original := S.reassembled_class hS ambient
  have h0 : BridgelessSphericalCubicMapData
      (phaseClosed k S.exterior S.outsideBoundaryEquiv.symm 0 ((n + 2) + 2)) := by
    change BridgelessSphericalCubicMapData
      (S.exterior.composeRotationSystem (asOpen (phasedTube k 0 ((n + 2) + 2)))
        S.outsideBoundaryEquiv.symm)
    rw [phasedTube_zero]
    exact original
  have hfirst := phaseClosed_class k S.exterior S.outsideBoundaryEquiv.symm
    hk 0 1 ((n + 2) + 2) (n + 2) h0
  have hsecond := phaseClosed_class k S.exterior S.outsideBoundaryEquiv.symm
    hk 1 (1 + 1) (n + 2) n hfirst
  refine ⟨hfirst, hsecond, ?_, ?_⟩
  · have hv := twistedTube_vertex_loss k (V := {v : V // S.outsideKeep v}) n
    omega
  · have hv := twistedTube_vertex_loss k (V := {v : V // S.outsideKeep v}) (n + 2)
    rw [Fintype.card_congr S.exteriorVertexEquiv] at hv
    omega

/-- Two applications remove exactly four rows, at every positive width. -/
theorem successive_vertex_loss :
    Fintype.card V = Fintype.card ({v : V // S.outsideKeep v} ⊕ (tube k n).V) + 8 * k := by
  rw [← Fintype.card_congr S.exteriorVertexEquiv]
  rw [Fintype.card_sum, Fintype.card_sum]
  simp only [← Nat.card_eq_fintype_card, tube_vertex_card]
  ring

/-- One actual intermediate witness is consumed by both lifts. -/
theorem successive_reconstruct
    (c : S.secondShortening.EdgeColoring Color)
    (hc : S.secondShortening.IsTaitEdgeColoring c) :
    ∃ middle : S.firstShortening.EdgeColoring Color,
      ∃ result : RS.EdgeColoring Color,
      S.firstShortening.IsTaitEdgeColoring middle ∧ RS.IsTaitEdgeColoring result ∧
      (∀ d, middle (S.firstShortening.edgeOf (composeDartEquiv (.inl d))) =
        c (S.secondShortening.edgeOf (composeDartEquiv (.inl d)))) ∧
      (∀ d, result (RS.edgeOf (S.exteriorDart d)) =
        middle (S.firstShortening.edgeOf (composeDartEquiv (.inl d)))) := by
  obtain ⟨middle, hm, hmc⟩ :=
    phaseClosed_reconstruct k S.exterior S.outsideBoundaryEquiv.symm 1 n c hc
  obtain ⟨old, hold, hoc⟩ := twistedTube_closed_reconstruct k S.exterior
    S.outsideBoundaryEquiv.symm (n + 2) middle hm
  obtain ⟨result, hresult, hmap⟩ := exists_taitColoring_of_dartEquiv S.reassembled RS
    S.reassemblyDartEquiv S.exteriorVertexEquiv S.reassemblyDartEquiv_alpha
    S.reassemblyDartEquiv_vert old hold
  refine ⟨middle, result, hm, hresult, hmc, ?_⟩
  intro d
  have h := hmap (composeDartEquiv (.inl d))
  rw [S.reassemblyDartEquiv_left] at h
  exact h.trans (hoc d)

end
end Mettapedia.GraphTheory.FourColor.TubeSlab.SlabOf
