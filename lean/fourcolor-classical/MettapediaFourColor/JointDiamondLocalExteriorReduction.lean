import MettapediaFourColor.JointDiamondPhysicalReconstruction
import MettapediaFourColor.DiamondCoupledWiringCuts
import MettapediaFourColor.DiamondCoupledWiringFaces
import MettapediaFourColor.DiamondCoupledWiringVertices
import Mettapedia.GraphTheory.FourColor.OpenTanglePortFaceCount
import Mettapedia.GraphTheory.FourColor.OpenTangleVertexReflection

/-!
# Coupled diamond reduction with local exterior geometry

The exterior's connectedness and absence of bridges exclude every
nonconstant cut of size at most one. The exact opposite boundary return
then supplies the face count for the two free wires and the coupled core.
Consequently the replacement preserves the connected bridgeless spherical
cubic class and removes twelve vertices.

No internal-six normal-form assumption is used. The local exterior
hypotheses and physical noncrossing still require independent geometric
supply at an occurrence. The reconstruction starts from each specified
smaller colouring and retains its actual finite exterior history.
-/

namespace FourColor.JointDiamondLocalExteriorReduction

open Mettapedia.GraphTheory.FourColor
open GoertzelV24OpenTangleComposition
open GoertzelV24CompositeSeamMultigraph GoertzelV24CompositeSeamCubic
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceCurvatureBulk
open OpenTangleMarkedFace OpenTanglePortReplacement BoundarySmallCutProfile
open GoertzelV24FaceOrbitIncidence
open GoertzelV24RotationSpliceConstructor
open JointDiamondPatch.Tangle
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (O : OpenTangleData V I (Fin 8))

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
/-- This is the ordinary zero/one-cut characterization of a connected
bridgeless exterior, independent of the diamond's colouring certificate. -/
theorem small_cut_constant (connected : (sideMultigraph O).Connected)
    (bridgeless : (sideMultigraph O).Bridgeless)
    (s : V → Bool) (small : cutSize (sideMultigraph O) s ≤ 1) :
    ∀ u v, s u = s v := by
  have noCut := SmallCutConnectedBridgeless.no_small_cut_of_connected_bridgeless
    (sideMultigraph O) connected bridgeless
  intro u v
  cases hu : s u <;> cases hv : s v
  · rfl
  · exact (noCut ⟨s, ⟨v, hv⟩, ⟨u, hu⟩, small⟩).elim
  · exact (noCut ⟨s, ⟨u, hu⟩, ⟨v, hv⟩, small⟩).elim
  · rfl

theorem wired_structural (separated : DiamondCoupledWiring.Rotation.Separated O)
    (connected : (sideMultigraph O).Connected)
    (bridgeless : (sideMultigraph O).Bridgeless) :
    (GoertzelV24FaceDualConnectedness.rotationPrimalGraph
      (DiamondCoupledWiring.Rotation.closed O separated)).Connected ∧
      GoertzelV24RotationEdgeBridge.EdgeBridgeFree
        (DiamondCoupledWiring.Rotation.closed O separated) := by
  apply DiamondCoupledWiring.Rotation.structural O separated connected
  intro s small _ _
  exact small_cut_constant O connected bridgeless s small

/-- Six faces disappear together with eighteen edges and twelve vertices.
Both free-wire blocks participate in this exact calculation. -/
theorem face_decrease (separated : DiamondCoupledWiring.Rotation.Separated O)
    (opposite : returnCode O = (finRotate 8)⁻¹) :
    Fintype.card (OrbitFace (DiamondCoupledWiring.Rotation.closed O separated)) + 6 =
      Fintype.card (OrbitFace (O.composeRotationSystem piece (Equiv.refl _))) := by
  have before := OpenTanglePortFaceCount.face_count O piece (Equiv.refl _)
  rw [opposite, piece_returnCode, piece_face_count] at before
  have hbefore : (Equiv.Perm.partition
      (Equiv.sumCongr (finRotate 8)⁻¹ (finRotate 8))).parts.card = 2 := by decide +kernel
  have hafter : (Equiv.Perm.partition
      (Equiv.sumCongr (finRotate 8)⁻¹ (finRotate 8) *
        MatchedSeam.seamSwap (Equiv.refl (Fin 8)))).parts.card = 8 := by decide +kernel
  have after := DiamondCoupledWiring.Rotation.face_count_opposite O separated opposite
  change Fintype.card (OrbitFace (O.composeRotationSystem piece (Equiv.refl _))) + _ = _ at before
  omega

/-- All smaller-map geometry is derived from the original map and its
local exterior. It is not supplied as an induction hypothesis. -/
theorem smaller_class (separated : DiamondCoupledWiring.Rotation.Separated O)
    (connected : (sideMultigraph O).Connected)
    (bridgeless : (sideMultigraph O).Bridgeless)
    (opposite : returnCode O = (finRotate 8)⁻¹)
    (original : BridgelessSphericalCubicMapData
      (O.composeRotationSystem piece (Equiv.refl _))) :
    BridgelessSphericalCubicMapData
      (DiamondCoupledWiring.Rotation.closed O separated) := by
  have structural := wired_structural O separated connected bridgeless
  refine ⟨⟨?_, ?_⟩, structural.1, ?_, structural.2⟩
  · exact DiamondCoupledWiring.Rotation.cubic O separated
      (OpenTangleVertexReflection.exterior_isCubic O piece (Equiv.refl _)
        original.spherical.cubic)
  · have oldDarts :=
      (O.composeRotationSystem piece (Equiv.refl _)).card_darts_eq_twice_card_edges
    have newDarts :=
      (DiamondCoupledWiring.Rotation.closed O separated).card_darts_eq_twice_card_edges
    change Fintype.card ((I ⊕ Fin 34) ⊕ (Fin 8 ⊕ Fin 8)) = _ at oldDarts
    change Fintype.card ((I ⊕ Fin 8) ⊕ Fin 6) = _ at newDarts
    simp only [Fintype.card_sum, Fintype.card_fin] at oldDarts newDarts
    have faces := face_decrease O separated opposite
    have euler := original.spherical.euler
    simp only [Fintype.card_sum, Fintype.card_fin] at euler ⊢
    omega
  · exact DiamondCoupledWiring.Rotation.rotation_cyclic O separated
      (OpenTangleVertexReflection.exterior_rotationCyclic O piece (Equiv.refl _)
        original.vertexRotationCyclic)

/-- Strict descent and the specified-input reconstruction theorem combine
without a global internal-six condition. Local guard supply is separate. -/
theorem strict_reduction (separated : DiamondCoupledWiring.Rotation.Separated O)
    (connected : (sideMultigraph O).Connected)
    (bridgeless : (sideMultigraph O).Bridgeless)
    (opposite : returnCode O = (finRotate 8)⁻¹)
    (original : BridgelessSphericalCubicMapData
      (O.composeRotationSystem piece (Equiv.refl _)))
    (noncrossing : ∀ c (hc : IsProper c), KempeMatchingChromogram.Noncrossing
      (PhysicalKempeHistory.orderedMate (ofOpenTangleData O) (Equiv.refl _)
        (isCubic_ofOpenTangleData O
          (OpenTangleVertexReflection.exterior_isCubic O piece (Equiv.refl _)
            original.spherical.cubic))
        c hc .bluePurple)) :
    Fintype.card (V ⊕ Fin 2) + 12 = Fintype.card (V ⊕ Fin 14) ∧
      Fintype.card (V ⊕ Fin 2) < Fintype.card (V ⊕ Fin 14) ∧
      BridgelessSphericalCubicMapData (DiamondCoupledWiring.Rotation.closed O separated) ∧
      (RotationSystemTaitColorable (DiamondCoupledWiring.Rotation.closed O separated) →
        RotationSystemTaitColorable (O.composeRotationSystem piece (Equiv.refl _))) := by
  refine ⟨vertex_decrease (V := V), ?_,
    smaller_class O separated connected bridgeless opposite original, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · rintro ⟨c, hc⟩
    obtain ⟨_, _, result, _, _, _, hresult, _⟩ :=
      JointDiamondPhysicalReconstruction.every_smaller_input O separated
        (isCubic_ofOpenTangleData O
          (OpenTangleVertexReflection.exterior_isCubic O piece (Equiv.refl _)
            original.spherical.cubic))
        noncrossing c hc
    exact ⟨result, hresult⟩

end
end FourColor.JointDiamondLocalExteriorReduction
