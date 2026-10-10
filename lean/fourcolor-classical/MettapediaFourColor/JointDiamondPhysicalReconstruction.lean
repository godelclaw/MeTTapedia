import MettapediaFourColor.JointDiamondIntrinsic
import MettapediaFourColor.PhysicalKempeHistory

/-!
# Physical reconstruction from a specified coupled-wiring colouring

The given smaller-map colouring determines one complete exterior field.
The shared diamond repair is applied to its reachable relation, so the
reconstructed field is connected to that input by a finite history of
actual saturated-component switches. All eight ports use the same final
exterior witness, and closed sewing reads back that complete field.

The exterior's cubic structure and physical noncrossing are explicit
geometric hypotheses. Occurrence supply and recursive class preservation
remain separate from this reconstruction theorem.
-/

namespace FourColor.JointDiamondPhysicalReconstruction

open Mettapedia.GraphTheory.FourColor
open GoertzelV24OpenTangleComposition
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity
open GoertzelV24TwoEdgeCutMinimality PortTangleKempeHistory
open JointDiamondPatch.Tangle

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (O : OpenTangleData V I (Fin 8))

/-- A joint wiring witness repairs the specified physical exterior, rather
than choosing a field from an unrestricted existential trace relation. -/
theorem repair
    (cubic : IsCubic (ofOpenTangleData O))
    (initial : PortTangle.Coloring (ofOpenTangleData O)) (proper : IsProper initial)
    (noncrossing : ∀ c (hc : IsProper c), KempeMatchingChromogram.Noncrossing
      (PhysicalKempeHistory.orderedMate (ofOpenTangleData O) (Equiv.refl _)
        cubic c hc .bluePurple))
    (k : DiamondCoupledWiring.Coloring)
    (agreement : PhysicalKempeHistory.encode (ofOpenTangleData O) (Equiv.refl _)
      initial = DiamondCoupledWiring.word k) :
    ∃ (final : PortTangle.Coloring (ofOpenTangleData O))
      (patch : graph.Coloring Color),
      History (ofOpenTangleData O) initial final ∧ IsProper final ∧
        ∀ p, final.color (.inr p) = colouring patch (.inr p) := by
  let Q := PhysicalKempeHistory.ReachableTrace (ofOpenTangleData O) (Equiv.refl _) initial
  have closed : KempeClosed Q := PhysicalKempeHistory.reachable_closed
    (ofOpenTangleData O) (Equiv.refl _) cubic initial proper noncrossing
  obtain ⟨et, ht, final, history, he⟩ :=
    DiamondCoupledWiring.repair k Q closed ⟨initial, .nil initial, agreement⟩
  obtain ⟨patch, rfl⟩ := (DiamondConfigurations.reducibilityTrace004 et).mp ht
  refine ⟨final, patch, history, history.isProper _ proper, ?_⟩
  rw [← boundary_reference] at he
  have words : (fun p : Fin 8 => PhysicalKempeBoundary.palette.symm
      (final.color (.inr p))) = fun p => referenceColour patch (.inr p) := by
    apply List.ofFn_injective
    simpa only [PhysicalKempeHistory.encode, word, Equiv.refl_apply,
      List.ofFn_eq_map] using he
  intro p
  apply PhysicalKempeBoundary.palette.symm.injective
  simpa only [colouring, Equiv.symm_apply_apply] using congrFun words p

/-- The same final exterior field supplies every seam and every retained
dart in the reconstructed original map. -/
theorem reconstruct_open
    (cubic : IsCubic (ofOpenTangleData O))
    (initial : PortTangle.Coloring (ofOpenTangleData O)) (proper : IsProper initial)
    (noncrossing : ∀ c (hc : IsProper c), KempeMatchingChromogram.Noncrossing
      (PhysicalKempeHistory.orderedMate (ofOpenTangleData O) (Equiv.refl _)
        cubic c hc .bluePurple))
    (k : DiamondCoupledWiring.Coloring)
    (agreement : PhysicalKempeHistory.encode (ofOpenTangleData O) (Equiv.refl _)
      initial = DiamondCoupledWiring.word k) :
    ∃ (final : PortTangle.Coloring (ofOpenTangleData O))
      (result : (O.composeRotationSystem piece (Equiv.refl _)).EdgeColoring
        Mettapedia.GraphTheory.FourColor.Color),
      History (ofOpenTangleData O) initial final ∧ IsProper final ∧
        (O.composeRotationSystem piece (Equiv.refl _)).IsTaitEdgeColoring result ∧
        ∀ d, result ((O.composeRotationSystem piece (Equiv.refl _)).edgeOf
          (composeDartEquiv (.inl d))) = final.color d := by
  obtain ⟨final, patch, history, hfinal, matched⟩ :=
    repair O cubic initial proper noncrossing k agreement
  have houtside : OpenTangleClosedWitness.IsColor O final.color :=
    ⟨final.invariant, fun hv hn => hfinal.2 _ _ hv hn, hfinal.1⟩
  obtain ⟨result, hresult, readback⟩ := OpenTangleClosedWitness.glueOpen O piece
    (Equiv.refl _) final.color (colouring patch) houtside (colouring_valid patch) matched
  exact ⟨final, result, history, hfinal, hresult, readback⟩

/-- Every specified smaller colouring initiates its own terminating
physical repair. The smaller map's shared central edge is retained in the
joint contract; independent port possibilities are never substituted. -/
theorem every_smaller_input
    (separated : DiamondCoupledWiring.Rotation.Separated O)
    (cubic : IsCubic (ofOpenTangleData O))
    (noncrossing : ∀ c (hc : IsProper c), KempeMatchingChromogram.Noncrossing
      (PhysicalKempeHistory.orderedMate (ofOpenTangleData O) (Equiv.refl _)
        cubic c hc .bluePurple))
    (c : (DiamondCoupledWiring.Rotation.closed O separated).EdgeColoring
      Mettapedia.GraphTheory.FourColor.Color)
    (proper : (DiamondCoupledWiring.Rotation.closed O separated).IsTaitEdgeColoring c) :
    ∃ (initial final : PortTangle.Coloring (ofOpenTangleData O))
      (result : (O.composeRotationSystem piece (Equiv.refl _)).EdgeColoring
        Mettapedia.GraphTheory.FourColor.Color),
      (∀ d, initial.color d =
        c ((DiamondCoupledWiring.Rotation.closed O separated).edgeOf (.inl d))) ∧
      History (ofOpenTangleData O) initial final ∧ IsProper final ∧
        (O.composeRotationSystem piece (Equiv.refl _)).IsTaitEdgeColoring result ∧
        ∀ d, result ((O.composeRotationSystem piece (Equiv.refl _)).edgeOf
          (composeDartEquiv (.inl d))) = final.color d := by
  obtain ⟨l, k, hl, matched, readback⟩ :=
    DiamondCoupledWiring.Rotation.restrict O separated c proper
  let initial : PortTangle.Coloring (ofOpenTangleData O) := ⟨l, hl.1⟩
  have hinitial : IsProper initial := ⟨hl.2.2, fun _ _ hv hn => hl.2.1 hv hn⟩
  have agreement : PhysicalKempeHistory.encode (ofOpenTangleData O) (Equiv.refl _)
      initial = DiamondCoupledWiring.word k := by
    rw [← DiamondCoupledWiring.word_ports]
    simp only [PhysicalKempeHistory.encode, List.ofFn_eq_map]
    apply List.map_congr_left
    intro i _
    change PhysicalKempeBoundary.palette.symm (l (.inr i)) = _
    rw [matched, Equiv.symm_apply_apply]
  obtain ⟨final, result, history, hfinal, hresult, hreadback⟩ :=
    reconstruct_open O cubic initial hinitial noncrossing k agreement
  exact ⟨initial, final, result, readback, history, hfinal, hresult, hreadback⟩

end
end FourColor.JointDiamondPhysicalReconstruction
