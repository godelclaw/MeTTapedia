import Mettapedia.GraphTheory.FourColor.StoppedRowC32Selector

/-!
# Universal compatible repair for the literal chorded stopping map

The exact smaller-colouring classification supplies a checked selector for
every proper input. Colour-name transport carries its shared commands back
to the actual input. Three physical stages reconstruct a genuine colouring
of the original map, retaining the final repaired exterior. The literal
operation strictly removes twelve original vertices. Unbounded occurrence
supply and uniform family class preservation are separate obligations.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedRowC32UniversalRepair

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

open CubicRotationByteCertificate StoppedRowCommandCheck
open StoppedRowCommandConsumers.ChordedC32 StoppedRowC32Classification
open StoppedRowC32Selector RotationPatchCommands RotationPatchKempe StoppedRowColourTransport
open GoertzelV24HexagonPairingTargetAwareBoundary

theorem normalized_three_commands (j : Fin 10) :
    ThreeCommands RS keep (input j) (after3 j) :=
  ⟨after1 j, after2 j, .redBlue, .redPurple, .redBlue,
    flags j 0, flags j 1, flags j 2,
    (selector_checked j).1, (selector_checked j).2.1,
    (selector_checked j).2.2.1⟩

/-- Every proper induction input has a successful three-stage history;
no successful repair choices are assumed in the hypotheses. -/
theorem universal_repair (f : Fin 30 → Color)
    (proper : StarProper small (fun _ => True) f) :
    ∃ after full : Fin 48 → Color,
      ThreeCommands RS keep (pullback edgeMap f) after ∧
      Retains source keep after full ∧ StarProper source (fun _ => True) full := by
  obtain ⟨σ, hσ, j, hj⟩ := StoppedRowC32Classification.complete f proper
  refine ⟨σ ∘ after3 j, σ ∘ reconstructed j, ?_, ?_, ?_⟩
  · have initial : pullback edgeMap f = σ ∘ input j := by
      funext e
      rw [hj]
      rfl
    rw [initial]
    exact threeCommands_relabel RS keep σ hσ (normalized_three_commands j)
  · exact retains_relabel source keep σ (selector_checked j).2.2.2.1
  · exact starProper_relabel source (fun _ => True) σ hσ
      (selector_checked j).2.2.2.2

/-- The literal smaller-map colouring is lifted to a genuine source colouring
through a finite shared history. All old retained observations are respected. -/
theorem every_smaller_colouring
    (f : (small.rotation small_valid).EdgeColoring Color)
    (hf : (small.rotation small_valid).IsTaitEdgeColoring f) :
    ∃ after : Fin 48 → Color, ∃ full : RS.EdgeColoring Color,
      ThreeCommands RS keep (pullback edgeMap f) after ∧
      Reach RS keep (pullback edgeMap f) after ∧
      LocalProper RS keep after ∧ Retains source keep after full ∧
      RS.IsTaitEdgeColoring full := by
  have hp := starProper_of_tait small small_valid f hf
  obtain ⟨after, full, history, retains, proper⟩ := universal_repair f hp
  have initial := pullback_proper source source_valid small keep chart edgeMap f incidence hp
  have final := starProper_local source source_valid (fun _ => True) full proper
  refine ⟨after, colouringOfLocal RS full final, history,
    threeCommands_reach RS keep history,
    reach_proper RS keep (threeCommands_reach RS keep history) initial,
    retains, colouringOfLocal_tait RS full final⟩

/-- The same three intermediate fields describe actual saturated-region
switches on the retained source, followed by a genuine full reconstruction. -/
theorem physical_reconstruction
    (f : (small.rotation small_valid).EdgeColoring Color)
    (hf : (small.rotation small_valid).IsTaitEdgeColoring f) :
    ∃ one two after : Fin 48 → Color, ∃ full : RS.EdgeColoring Color,
      ∃ p q r : TaitColorPair,
      LocalProper RS keep (pullback edgeMap f) ∧
      PhysicalStage source source_valid keep (pullback edgeMap f) one p ∧
      PhysicalStage source source_valid keep one two q ∧
      PhysicalStage source source_valid keep two after r ∧
      LocalProper RS keep after ∧ Retains source keep after full ∧
      RS.IsTaitEdgeColoring full := by
  obtain ⟨after, full, history, reaches, proper, retains, tait⟩ := every_smaller_colouring f hf
  obtain ⟨one, two, p, q, r, a, b, c, h1, h2, h3⟩ := history
  exact ⟨one, two, after, full, p, q, r,
    pullback_proper source source_valid small keep chart edgeMap f incidence
      (starProper_of_tait small small_valid f hf),
    stage_physical source source_valid keep _ _ p a h1,
    stage_physical source source_valid keep _ _ q b h2,
    stage_physical source source_valid keep _ _ r c h3,
    proper, retains, tait⟩

/-- Literal deletion and strict descent now consume universal reconstruction. -/
theorem reducing_stop :
    LiteralDeletion source small keep 6 chart embedding row ports ∧
    IncidencePullback source small keep chart edgeMap ∧
    Fintype.card (Fin 20) < Fintype.card (Fin 32) ∧
    ∀ f : (small.rotation small_valid).EdgeColoring Color,
      (small.rotation small_valid).IsTaitEdgeColoring f →
      ∃ after : Fin 48 → Color, ∃ full : RS.EdgeColoring Color,
        ThreeCommands RS keep (pullback edgeMap f) after ∧
        Reach RS keep (pullback edgeMap f) after ∧
        LocalProper RS keep after ∧ Retains source keep after full ∧
        RS.IsTaitEdgeColoring full :=
  ⟨literal_deletion, incidence, strict_decrease, every_smaller_colouring⟩

end Mettapedia.GraphTheory.FourColor.StoppedRowC32UniversalRepair
