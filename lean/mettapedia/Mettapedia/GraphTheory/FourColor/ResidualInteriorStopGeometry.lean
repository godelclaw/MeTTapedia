import Mettapedia.GraphTheory.FourColor.ResidualInteriorExchange
import Mettapedia.GraphTheory.FourColor.StoppedJointSeam
import Mettapedia.GraphTheory.FourColor.StoppedResidualJointRepair

/-! # Retain the original stopping paths after an interior exchange

The changed map is read on the original dart and edge carriers. The edge
involution is unchanged; only the interior vertex attachments and rotations
change. Every protected stopping path avoids those two stars, so its full
incidence and return observations remain literal. These are geometric
observations, independent of the transported colouring.
-/

namespace Mettapedia.GraphTheory.FourColor.ResidualInteriorStopGeometry

open CubicRotationByteCertificate StoppedRowCommandConsumers.Residual228
open ResidualInteriorExchange GoertzelV24OpenTangleComposition OpenTangleData
open GoertzelV24RotationCutDartDecomposition
open GoertzelV24TwoEdgeCutMinimality GoertzelV24VertexSideReassembly
open GoertzelV24DeletedRegionRotationSplice GoertzelV24ComplementaryShoreBoundaryOrder
open GoertzelV24FaceDualConnectedness SerialTangleSmallCutTransfer

abbrev sourcePort (b : Fin 18 ⊕ Fin 18) : RS.D :=
  position 228 (StoppedRowCommandConsumers.Residual228.ports.read
    (StoppedResidualRingOccurrence.portIndex b))

theorem protected_paths : ∀ b : Fin 18 ⊕ Fin 18,
    outsideKeep (RS.vertOf (sourcePort b)) ∧
      outsideKeep (RS.vertOf (RS.rho (sourcePort b))) ∧
      outsideKeep (RS.vertOf (RS.alpha (RS.rho (sourcePort b)))) ∧
      outsideKeep (RS.vertOf (RS.phi (RS.rho (sourcePort b)))) ∧
      outsideKeep (RS.vertOf (RS.alpha (RS.phi (RS.rho (sourcePort b))))) := by
  decide +kernel

def legSwap : Equiv.Perm RS.D := Equiv.swap (rawDart (.inr 1)) (rawDart (.inr 3))

theorem exchanged_vertices_kept : ∀ b : Bool, keep (rawVertex b) := by decide +kernel

theorem exchanged_vertices_same_shore : ∀ b : Bool,
    StoppedCapDuals.inside 0 (rawVertex b) ↔ StoppedCapDuals.inside 0 9 := by
  decide +kernel

theorem vertex_swap_patch : ∀ d : FourPortInteriorReplacement.Dart,
    rawVertex ((FourPortInteriorReplacement.patch true).vertOf d) =
      RS.vertOf (legSwap (rawDart d)) := by decide +kernel

theorem native_joint_leg_equality :
    StoppedResidualJointRepair.f7 (RS.edgeOf (rawDart (.inr 1))) =
      StoppedResidualJointRepair.f7 (RS.edgeOf (rawDart (.inr 3))) := by decide +kernel

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
set_option backward.isDefEq.respectTransparency false

abbrev assemblyVertices := OpenTangleVertexOccurrence.vertices RS
  ResidualInteriorExchange.deleted root piece occurrence

theorem changed_alpha (d : changed.D) :
    assemblyDarts (changed.alpha d) = RS.alpha (assemblyDarts d) :=
  OpenTangleVertexOccurrence.darts_alpha RS ResidualInteriorExchange.deleted
    root piece occurrence 0 d

/-- One literal map on the original vertex, dart and edge names. -/
abbrev realized : RotationSystem (Fin 228) (Fin 342) where
  D := RS.D
  edgeOf := RS.edgeOf
  vertOf d := assemblyVertices (changed.vertOf (assemblyDarts.symm d))
  alpha := RS.alpha
  rho := assemblyDarts.permCongr changed.rho
  alpha_involutive := RS.alpha_involutive
  alpha_fixfree := RS.alpha_fixfree
  edge_alpha := RS.edge_alpha
  edge_fiber_two := RS.edge_fiber_two
  vert_rho d := by
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact congrArg assemblyVertices (changed.vert_rho (assemblyDarts.symm d))
  outer := RS.outer
  no_self_loops d := by
    intro h
    apply changed.no_self_loops (assemblyDarts.symm d)
    apply assemblyVertices.injective
    have a : assemblyDarts.symm (RS.alpha d) = changed.alpha (assemblyDarts.symm d) := by
      apply assemblyDarts.injective
      rw [Equiv.apply_symm_apply,changed_alpha,Equiv.apply_symm_apply]
    exact a ▸ h

theorem realized_class : BridgelessSphericalCubicMapData realized := by
  apply RotationSystemExactTransport.mapClass changed realized assemblyDarts
    assemblyVertices changed_alpha
  · intro d
    change assemblyVertices (changed.vertOf d) =
      assemblyVertices (changed.vertOf (assemblyDarts.symm (assemblyDarts d)))
    rw [assemblyDarts.symm_apply_apply]
  · intro d
    change assemblyDarts (changed.rho d) =
      assemblyDarts (changed.rho (assemblyDarts.symm (assemblyDarts d)))
    rw [assemblyDarts.symm_apply_apply]
  · exact changed_class

private theorem excluded (d : FourPortInteriorReplacement.Dart) :
    ¬ outsideKeep (RS.vertOf (rawDart d)) := by
  exact fun h => (dart_inside d) h

private theorem exterior_vertex (d : InternalDart RS outsideKeep ⊕ BoundaryDart RS outsideKeep) :
    changed.vertOf (composeDartEquiv (.inl d)) = old.vertOf (composeDartEquiv (.inl d)) := by
  cases d <;> rfl

private theorem exterior_rotation (d : InternalDart RS outsideKeep ⊕ BoundaryDart RS outsideKeep) :
    changed.rho (composeDartEquiv (.inl d)) = old.rho (composeDartEquiv (.inl d)) := by
  change (outside.composeData (FourPortInteriorReplacement.patch true) matching.symm).rho
      (composeDartEquiv (.inl d)) =
    (outside.composeData piece matching.symm).rho (composeDartEquiv (.inl d))
  rw [composeData_rho_apply,composeData_rho_apply]
  simp only [Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]

theorem vertex_fixed (d : RS.D) (hd : outsideKeep (RS.vertOf d)) :
    realized.vertOf d = RS.vertOf d := by
  obtain ⟨x,rfl⟩ := assemblyDarts.surjective d
  simp only [Equiv.symm_apply_apply]
  rcases x with (i | b) | (p | q)
  · change assemblyVertices (changed.vertOf (composeDartEquiv (.inl (.inl i)))) = _
    rw [exterior_vertex]
    exact OpenTangleVertexOccurrence.darts_vertex RS ResidualInteriorExchange.deleted
      root piece occurrence 0 (.inl (.inl i))
  · exact (excluded (.inl b) hd).elim
  · change assemblyVertices (changed.vertOf (composeDartEquiv (.inl (.inr p)))) = _
    rw [exterior_vertex]
    exact OpenTangleVertexOccurrence.darts_vertex RS ResidualInteriorExchange.deleted
      root piece occurrence 0 (.inr (.inl p))
  · exact (excluded (.inr q) hd).elim

theorem rotation_fixed (d : RS.D) (hd : outsideKeep (RS.vertOf d)) :
    realized.rho d = RS.rho d := by
  obtain ⟨x,rfl⟩ := assemblyDarts.surjective d
  simp only [realized,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rcases x with (i | b) | (p | q)
  · change assemblyDarts (changed.rho (composeDartEquiv (.inl (.inl i)))) = _
    rw [exterior_rotation]
    exact OpenTangleVertexOccurrence.darts_rotation RS ResidualInteriorExchange.deleted
      root piece occurrence 0 (.inl (.inl i))
  · exact (excluded (.inl b) hd).elim
  · change assemblyDarts (changed.rho (composeDartEquiv (.inl (.inr p)))) = _
    rw [exterior_rotation]
    exact OpenTangleVertexOccurrence.darts_rotation RS ResidualInteriorExchange.deleted
      root piece occurrence 0 (.inr (.inl p))
  · exact (excluded (.inr q) hd).elim

theorem face_step_fixed (d : RS.D) (hd : outsideKeep (RS.vertOf (RS.alpha d))) :
    realized.phi d = RS.phi d := rotation_fixed (RS.alpha d) hd

/-- Each original two- or three-step cap return survives the actual exchange. -/
theorem raw_returns : ∀ b : Fin 18 ⊕ Fin 18,
    OriginalCapShortReturns.RawReturn realized keep sourcePort b := by
  intro b
  have h := StoppedJointSeam.residual_raw_returns b
  have paths := protected_paths b
  have first := rotation_fixed (sourcePort b) paths.1
  have next := face_step_fixed (RS.rho (sourcePort b)) paths.2.2.1
  have last := face_step_fixed (RS.phi (RS.rho (sourcePort b))) paths.2.2.2.2
  unfold OriginalCapShortReturns.RawReturn at h ⊢
  rw [first]
  rw [vertex_fixed _ paths.2.1,vertex_fixed _ paths.2.2.1,next]
  rcases h with ⟨hk,ha,he | ⟨hk2,ha2,he⟩⟩
  · exact ⟨hk,ha,Or.inl he⟩
  · rw [vertex_fixed _ paths.2.2.2.1,vertex_fixed _ paths.2.2.2.2,last]
    exact ⟨hk,ha,Or.inr ⟨hk2,ha2,he⟩⟩

theorem legSwap_outside (d : RS.D) (hd : outsideKeep (RS.vertOf d)) : legSwap d = d := by
  have h1 : d ≠ rawDart (.inr 1) := by
    intro h; exact (excluded (.inr 1) (h ▸ hd)).elim
  have h3 : d ≠ rawDart (.inr 3) := by
    intro h; exact (excluded (.inr 3) (h ▸ hd)).elim
  exact Equiv.swap_apply_of_ne_of_ne h1 h3

/-- The only changed incidences move the two exchanged half-edges. -/
theorem vertex_swap (d : RS.D) : realized.vertOf d = RS.vertOf (legSwap d) := by
  obtain ⟨x,rfl⟩ := assemblyDarts.surjective d
  change assemblyVertices (changed.vertOf (assemblyDarts.symm (assemblyDarts x))) = _
  rw [assemblyDarts.symm_apply_apply]
  rcases x with (i | b) | (p | q)
  · have hd : outsideKeep (RS.vertOf (assemblyDarts (.inl (.inl i)))) := i.1.2
    have hv := vertex_fixed _ hd
    change assemblyVertices (changed.vertOf (assemblyDarts.symm
      (assemblyDarts (.inl (.inl i))))) = _ at hv
    rw [assemblyDarts.symm_apply_apply] at hv
    exact hv.trans (congrArg RS.vertOf (legSwap_outside _ hd)).symm
  · change rawVertex ((FourPortInteriorReplacement.patch true).vertOf (.inl b)) =
      RS.vertOf (legSwap (rawDart (.inl b)))
    exact vertex_swap_patch (.inl b)
  · have hd : outsideKeep (RS.vertOf (assemblyDarts (.inr (.inl p)))) := p.1.2
    have hv := vertex_fixed _ hd
    change assemblyVertices (changed.vertOf (assemblyDarts.symm
      (assemblyDarts (.inr (.inl p))))) = _ at hv
    rw [assemblyDarts.symm_apply_apply] at hv
    exact hv.trans (congrArg RS.vertOf (legSwap_outside _ hd)).symm
  · change rawVertex ((FourPortInteriorReplacement.patch true).vertOf (.inr q)) =
      RS.vertOf (legSwap (rawDart (.inr q)))
    exact vertex_swap_patch (.inr q)

theorem legSwap_kept (d : RS.D) : keep (RS.vertOf (legSwap d)) ↔ keep (RS.vertOf d) := by
  by_cases h1 : d = rawDart (.inr 1)
  · subst d
    simpa [legSwap,rawDart,rawVertex] using
      (iff_of_true (exchanged_vertices_kept true) (exchanged_vertices_kept false))
  · by_cases h3 : d = rawDart (.inr 3)
    · subst d
      simpa [legSwap,rawDart,rawVertex] using
        (iff_of_true (exchanged_vertices_kept false) (exchanged_vertices_kept true))
    · rw [show legSwap d = d from Equiv.swap_apply_of_ne_of_ne h1 h3]

theorem kept_original (d : RS.D) : keep (realized.vertOf d) ↔ keep (RS.vertOf d) := by
  rw [vertex_swap]
  exact legSwap_kept d

theorem shore_original (d : RS.D) :
    StoppedCapDuals.inside 0 (realized.vertOf d) ↔ StoppedCapDuals.inside 0 (RS.vertOf d) := by
  rw [vertex_swap]
  by_cases h1 : d = rawDart (.inr 1)
  · subst d
    simpa [legSwap,rawDart,rawVertex] using
      (exchanged_vertices_same_shore true).trans (exchanged_vertices_same_shore false).symm
  · by_cases h3 : d = rawDart (.inr 3)
    · subst d
      simpa [legSwap,rawDart,rawVertex] using
        (exchanged_vertices_same_shore false).trans (exchanged_vertices_same_shore true).symm
    · rw [show legSwap d = d from Equiv.swap_apply_of_ne_of_ne h1 h3]

/-- One shared edge field remains proper on every retained star. -/
theorem retained_field (c : Fin 342 → Color)
    (proper : RotationPatchKempe.LocalProper RS keep c)
    (same : c (RS.edgeOf (rawDart (.inr 1))) = c (RS.edgeOf (rawDart (.inr 3)))) :
    RotationPatchKempe.LocalProper realized keep c := by
  have colours (d : RS.D) : c (RS.edgeOf (legSwap d)) = c (RS.edgeOf d) := by
    by_cases h1 : d = rawDart (.inr 1)
    · subst d; simpa only [legSwap,Equiv.swap_apply_left] using same.symm
    · by_cases h3 : d = rawDart (.inr 3)
      · subst d; simpa only [legSwap,Equiv.swap_apply_right] using same
      · rw [show legSwap d = d from Equiv.swap_apply_of_ne_of_ne h1 h3]
  constructor
  · intro d hd
    rw [vertex_swap] at hd
    exact (colours d) ▸ proper.1 (legSwap d) hd
  · intro d e hd hv hn
    rw [vertex_swap] at hd
    rw [vertex_swap,vertex_swap] at hv
    have hp := proper.2 (legSwap d) (legSwap e) hd hv (legSwap.injective.ne hn)
    simpa only [colours] using hp

theorem native_retained_field :
    RotationPatchKempe.LocalProper realized keep StoppedResidualJointRepair.f7 :=
  retained_field _ StoppedResidualJointRepair.proper7 native_joint_leg_equality

end
end Mettapedia.GraphTheory.FourColor.ResidualInteriorStopGeometry
