import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSystemKauffmanParity

/-! # Literal face potentials for one actual source switch

Graph backing transports the same component, edges and quotient faces.
The switched field is obtained by adding the missing colour to the old
potential on the exact face set bounded by that component. This records
the complete field change, including all other bicoloured circuits.
-/

namespace Mettapedia.GraphTheory.FourColor.RotationKempeFaceTranslation

open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24KauffmanFacePotential GoertzelV24KauffmanParity
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24RotationSystemPrimalColorTransport
open GoertzelV24RotationSystemPrimalEdgePresentation GoertzelV24RotationSystemPrimalFaceTransport
open GoertzelV24RotationSystemPrimalGeometryTransport GoertzelV24MinimalGraphBackedPresentation
open GoertzelV24RotationSystemKauffmanParity

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (RS : RotationSystem V E) (injective : Function.Injective RS.endpoints)
  (sphere : BridgelessSphericalCubicMapData RS) (twoSided : OrbitFacesTwoSided RS)
  (C : RS.EdgeColoring Color) (proper : RS.IsTaitEdgeColoring C)
  {a b : Color} (valid : ValidColorPair a b)
  (K : (C.bicoloredSubgraph a b).ConnectedComponent) (base : OrbitFace RS)

include injective sphere twoSided proper valid in
/-- The represented switch changes one actual face potential by the
forced missing colour on its exact facial boundary set. -/
theorem source_face_translation :
    ∃ faces : Finset (OrbitFace RS), ∃ old next : OrbitFace RS → Color,
      base ∉ faces ∧
      (∀ d, old (dartOrbitFace RS d) + old (dartOrbitFace RS (RS.alpha d)) = C (RS.edgeOf d)) ∧
      (∀ d, next (dartOrbitFace RS d) + next (dartOrbitFace RS (RS.alpha d)) =
        C.swapOnKempeComponent a b K (RS.edgeOf d)) ∧
      (∀ face, next face = old face + if face ∈ faces then a+b else 0) ∧
      (∀ d, RS.edgeOf d ∈ C.kempeComponentSet a b K ↔
        ((dartOrbitFace RS d ∈ faces ∧ dartOrbitFace RS (RS.alpha d) ∉ faces) ∨
         (dartOrbitFace RS d ∉ faces ∧ dartOrbitFace RS (RS.alpha d) ∈ faces))) := by
  classical
  let data := graphData RS injective
  let c := graphEdgeColoring RS injective C
  let k := graphKempeComponent RS injective C a b K
  let faceMap := graphFaceEquiv RS injective
  have geom := graphData_bridgelessSphericalCubicMapData RS injective sphere
  have two := graphData_orbitFacesTwoSided RS injective twoSided
  have cp := graphEdgeColoring_isTait RS injective C proper
  obtain ⟨coordinates⟩ := exists_colorFacePotential_of_tait data geom two c cp
  obtain ⟨rawRegion,rawBoundary⟩ := exists_faceSet_separates_iff_mem_kempeComponent data geom two c cp valid k
  have chosen : ∃ region : Finset (OrbitFace data.toRotationSystem),
      faceMap base ∉ region ∧ ∀ d, data.toRotationSystem.edgeOf d ∈ c.kempeComponentSet a b k ↔
        ((dartOrbitFace data.toRotationSystem d ∈ region ∧
          dartOrbitFace data.toRotationSystem (data.toRotationSystem.alpha d) ∉ region) ∨
         (dartOrbitFace data.toRotationSystem d ∉ region ∧
          dartOrbitFace data.toRotationSystem (data.toRotationSystem.alpha d) ∈ region)) := by
    by_cases outside : faceMap base ∈ rawRegion
    · refine ⟨rawRegionᶜ,by simpa only [Finset.mem_compl,not_not] using outside,?_⟩
      intro d
      rw [rawBoundary d]
      simp only [Finset.mem_compl,not_not]
      tauto
    · exact ⟨rawRegion,outside,rawBoundary⟩
  obtain ⟨region,outsideBase,boundary⟩ := chosen
  let faces : Finset (OrbitFace RS) := Finset.univ.filter fun f => faceMap f ∈ region
  let translated := coordinates.translate region (a+b)
  have boundaryChain := faceSetBoundaryColor_eq_componentIndicator data two c k region boundary
  have chain : (fun e => c e + faceSetBoundaryColor data region (a+b) e) =
      graphEdgeColoring RS injective (C.swapOnKempeComponent a b K) := by
    rw [graphEdgeColoring_swapOnKempeComponent, boundaryChain]
    exact add_componentIndicator_eq_swapOnKempeComponent c k
  refine ⟨faces,fun f => coordinates.potential (faceMap f),
    fun f => translated.potential (faceMap f),?_,?_,?_,?_,?_
    ⟩
  · simpa only [faces,Finset.mem_filter,Finset.mem_univ,true_and] using outsideBase
  · intro d
    have observed := coordinates.incident_add two (primalDartEquiv RS injective d)
    change coordinates.potential (dartOrbitFace data.toRotationSystem (primalDartEquiv RS injective d)) +
      coordinates.potential (dartOrbitFace data.toRotationSystem (primalDartEquiv RS injective (RS.alpha d))) = _
    rw [primalDartEquiv_alpha]
    simpa only [data,c,SimpleGraphDartRotation.Data.toRotationSystem_alpha,
      graphData_edgeOf_primalDartEquiv_eq_edgeEquiv,graphEdgeColoring_apply] using observed
  · intro d
    have observed := translated.incident_add two (primalDartEquiv RS injective d)
    rw [congrFun chain] at observed
    change translated.potential (dartOrbitFace data.toRotationSystem (primalDartEquiv RS injective d)) +
      translated.potential (dartOrbitFace data.toRotationSystem (primalDartEquiv RS injective (RS.alpha d))) = _
    rw [primalDartEquiv_alpha]
    simpa only [data,SimpleGraphDartRotation.Data.toRotationSystem_alpha,
      graphData_edgeOf_primalDartEquiv_eq_edgeEquiv,graphEdgeColoring_apply] using observed
  · intro f
    change coordinates.potential (faceMap f) + faceSetColorIndicator data region (a+b) (faceMap f) = _
    simp only [faces,Finset.mem_filter,Finset.mem_univ,true_and,faceSetColorIndicator]
  · intro d
    have observed := boundary (primalDartEquiv RS injective d)
    rw [graphData_edgeOf_primalDartEquiv_eq_edgeEquiv,
      edgeEquiv_mem_graphKempeComponentSet_iff] at observed
    simp only [faces,Finset.mem_filter,Finset.mem_univ,true_and]
    change _ ↔ ((faceMap (dartOrbitFace RS d) ∈ region ∧
      faceMap (dartOrbitFace RS (RS.alpha d)) ∉ region) ∨
      (faceMap (dartOrbitFace RS d) ∉ region ∧
       faceMap (dartOrbitFace RS (RS.alpha d)) ∈ region))
    change _ ↔ ((dartOrbitFace data.toRotationSystem (primalDartEquiv RS injective d) ∈ region ∧
      dartOrbitFace data.toRotationSystem (primalDartEquiv RS injective (RS.alpha d)) ∉ region) ∨
      (dartOrbitFace data.toRotationSystem (primalDartEquiv RS injective d) ∉ region ∧
       dartOrbitFace data.toRotationSystem (primalDartEquiv RS injective (RS.alpha d)) ∈ region))
    rw [primalDartEquiv_alpha]
    exact observed

end
end Mettapedia.GraphTheory.FourColor.RotationKempeFaceTranslation
