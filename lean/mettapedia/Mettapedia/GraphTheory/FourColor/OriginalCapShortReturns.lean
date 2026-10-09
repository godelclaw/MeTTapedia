import Mettapedia.GraphTheory.FourColor.JointStoppingSeamReduction
import Mettapedia.GraphTheory.FourColor.OpenTangleIsomorphism
import Mettapedia.GraphTheory.FourColor.OpenTangleBoundaryReindexWitness

/-! # Read short cap returns on the original source darts

The vertex-side partition uses classical membership tests. Bounded source
observations can instead be checked on the original rotation, then transported
through its exact retained-dart partition. No new rotation or face table is
needed for the grown source.
-/

namespace Mettapedia.GraphTheory.FourColor.OriginalCapShortReturns

open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition
open OpenTangleMarkedFace JointStoppingSeamReduction ZigzagRing

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E) (keep : V → Prop) {k : Nat} [NeZero k]

/-- Complete original incidences along a two- or three-step cap return. -/
def RawReturn (port : Fin k ⊕ Fin k → RS.D) (b : Fin k ⊕ Fin k) : Prop :=
  keep (RS.vertOf (RS.rho (port b))) ∧
    keep (RS.vertOf (RS.alpha (RS.rho (port b)))) ∧
    (RS.phi (RS.rho (port b)) = port ((boundaryPerm k).symm b) ∨
      keep (RS.vertOf (RS.phi (RS.rho (port b)))) ∧
        keep (RS.vertOf (RS.alpha (RS.phi (RS.rho (port b))))) ∧
        RS.phi (RS.phi (RS.rho (port b))) = port ((boundaryPerm k).symm b))

instance rawReturnDecidable [DecidablePred keep] (port : Fin k ⊕ Fin k → RS.D)
    (b : Fin k ⊕ Fin k) : Decidable (RawReturn RS keep port b) := by
  unfold RawReturn
  infer_instance

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable (outer : RetainedDart RS keep) (ports : Fin k ⊕ Fin k ≃ BoundaryDart RS keep)

abbrev caps := (ofVertexSide RS keep outer).reindexBoundary ports

def reading (d : InternalDart RS keep ⊕ (Fin k ⊕ Fin k)) : RS.D :=
  ((retainedDartEquivInternalSumBoundary RS keep).symm
    (boundaryReindexDartEquiv ports d)).1

omit [NeZero k] in
theorem reading_injective : Function.Injective (reading RS keep ports) :=
  Subtype.val_injective.comp ((retainedDartEquivInternalSumBoundary RS keep).symm.injective.comp
    (boundaryReindexDartEquiv ports).injective)

omit [NeZero k] in
theorem reading_rotation (d) :
    reading RS keep ports ((caps RS keep outer ports).rho d) =
      RS.rho (reading RS keep ports d) := by
  unfold reading
  have h := (OpenTangleIsomorphism.boundaryReindex (ofVertexSide RS keep outer) ports).rotation d
  change boundaryReindexDartEquiv ports ((caps RS keep outer ports).rho d) =
    (ofVertexSide RS keep outer).rho (boundaryReindexDartEquiv ports d) at h
  change ((retainedDartEquivInternalSumBoundary RS keep).symm
      (boundaryReindexDartEquiv ports ((caps RS keep outer ports).rho d))).val = _
  rw [h, ofVertexSide_rho_underlying]
  rfl

omit [NeZero k] in
theorem reading_vertex (d) :
    RS.vertOf (reading RS keep ports d) = ((caps RS keep outer ports).vertOf d).val := by
  cases d <;> rfl

omit [NeZero k] in
/-- A genuine source colouring restricts to every retained cap dart. -/
theorem open_colour (c : RS.EdgeColoring Color) (hc : RS.IsTaitEdgeColoring c) :
    OpenTangleClosedWitness.IsColor (caps RS keep outer ports)
      (fun d => c (RS.edgeOf (reading RS keep ports d))) := by
  refine ⟨?_, ?_, fun d => hc _⟩
  · intro i
    change c (RS.edgeOf (RS.alpha i.1.1)) = c (RS.edgeOf i.1.1)
    rw [RS.edge_alpha]
  · intro d e hv hne
    have same : RS.vertOf (reading RS keep ports d) =
        RS.vertOf (reading RS keep ports e) := by
      rw [reading_vertex, reading_vertex, hv]
    apply c.valid
    apply RS.edgeAdjacencyGraph_adj_iff.mpr
    refine ⟨?_, RS.vertOf (reading RS keep ports d), ?_, ?_⟩
    · intro he
      apply hne
      apply reading_injective RS keep ports
      exact RS.edgeOf_injOn_dartsAt (RS.vertOf (reading RS keep ports d))
        (by simp [RotationSystem.dartsAt]) (by simp [RotationSystem.dartsAt, same]) he
    · exact RS.mem_endpoints_iff.mpr ⟨reading RS keep ports d, RS.mem_dartsOn.mpr rfl, rfl⟩
    · exact RS.mem_endpoints_iff.mpr ⟨reading RS keep ports e, RS.mem_dartsOn.mpr rfl, same.symm⟩

omit [NeZero k] in
theorem phi_boundary (b) :
    reading RS keep ports (openPhi (caps RS keep outer ports) (.inr b)) =
      RS.rho (ports b).1.1 := by
  change reading RS keep ports ((caps RS keep outer ports).rho (.inr b)) = _
  rw [reading_rotation]
  rfl

omit [NeZero k] in
theorem phi_interior (i : InternalDart RS keep) :
    reading RS keep ports (openPhi (caps RS keep outer ports) (.inl i)) =
      RS.phi i.1.1 := by
  change reading RS keep ports ((caps RS keep outer ports).rho
    (.inl ((caps RS keep outer ports).interiorAlpha i))) = _
  rw [reading_rotation]
  rfl

/-- Every guard is obtained from observations of the actual source. -/
theorem port_return (observed : ∀ b, RawReturn RS keep (fun b => (ports b).1.1) b) :
    ∀ b, PortReturn k (caps RS keep outer ports) b := by
  intro b
  obtain ⟨hkeep,halpha,hend⟩ := observed b
  let a : InternalDart RS keep := ⟨⟨RS.rho (ports b).1.1,hkeep⟩,halpha⟩
  have first : openPhi (caps RS keep outer ports) (.inr b) = .inl a := by
    apply reading_injective RS keep ports
    rw [phi_boundary]
    rfl
  rcases hend with hend | ⟨hkeep2,halpha2,hend⟩
  · have last : openPhi (caps RS keep outer ports) (.inl a) =
        .inr ((boundaryPerm k).symm b) := by
      apply reading_injective RS keep ports
      rw [phi_interior]
      exact hend
    simp only [PortReturn, first, last]
  · let c : InternalDart RS keep := ⟨⟨RS.phi a.1.1,hkeep2⟩,halpha2⟩
    have middle : openPhi (caps RS keep outer ports) (.inl a) = .inl c := by
      apply reading_injective RS keep ports
      rw [phi_interior]
      rfl
    have last : openPhi (caps RS keep outer ports) (.inl c) =
        .inr ((boundaryPerm k).symm b) := by
      apply reading_injective RS keep ports
      rw [phi_interior]
      exact hend
    simpa only [PortReturn, first, middle] using last

end
end Mettapedia.GraphTheory.FourColor.OriginalCapShortReturns
