import Mettapedia.GraphTheory.FourColor.GoertzelV24KauffmanZeroFaceParity
import Mettapedia.GraphTheory.FourColor.GoertzelV24PrimalCycleFacialBond

/-! # Odd faces inside a bichromatic boundary

The total incidence of a facial region, modulo two, is the size of its
binary edge boundary. A boundary supported on two colours of a proper
cubic colouring is an alternating cycle system and has even size.
Consequently a pentagon/hexagon region with such a boundary contains an
even number of pentagons. A marked pentagon therefore requires another
pentagon in the same region; a hexagon-only remainder is impossible.

The region is a set of actual quotient faces. Connectivity, a selected
side of an alternating source cycle, and an unlocking exchange are not
inferred from the parity equation.
-/

namespace Mettapedia.GraphTheory.FourColor.AlternatingFaceRegionParity

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24PrimalCycleSpace
open GoertzelV24KauffmanFacePotential GoertzelV24KauffmanZeroFaceParity
open GoertzelV24OrbitFaceParityBoundary GoertzelV24SimpleGraphTaitBridge

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E]

/-- Selected facial perimeter counts every selected dart once, including
both occurrences of an edge internal to the region. -/
theorem selected_dart_sum (RS : RotationSystem V E) (faces : Finset (OrbitFace RS)) :
    (∑ dart : RS.D, if dartOrbitFace RS dart ∈ faces then (1 : F2) else 0) =
      ∑ face ∈ faces, ((orbitFaceDarts RS face).card : F2) := by
  calc
    _ = ∑ dart : RS.D, ∑ face ∈ faces,
        if dartOrbitFace RS dart = face then (1 : F2) else 0 := by simp
    _ = ∑ face ∈ faces, ∑ dart : RS.D,
        if dartOrbitFace RS dart = face then (1 : F2) else 0 := Finset.sum_comm
    _ = _ := by simp only [← Finset.sum_filter,Finset.sum_const,
      nsmul_eq_mul,mul_one,orbitFaceDarts]

/-- A five/six-face region has perimeter parity equal to its pentagon
count. This statement uses facial dart multiplicity, not edge support. -/
theorem perimeter_parity (RS : RotationSystem V E) (faces : Finset (OrbitFace RS))
    (lengths : ∀ face ∈ faces,
      (orbitFaceDarts RS face).card = 5 ∨ (orbitFaceDarts RS face).card = 6) :
    (∑ edge : E, orbitFaceParityBoundaryLinearMap RS
      (fun face => if face ∈ faces then 1 else 0) edge) =
      ((faces.filter fun face => (orbitFaceDarts RS face).card = 5).card : F2) := by
  rw [sum_orbitFaceParityBoundary_eq_sum_darts,selected_dart_sum]
  calc
    _ = ∑ face ∈ faces, if (orbitFaceDarts RS face).card = 5 then (1 : F2) else 0 := by
      apply Finset.sum_congr rfl
      intro face hf
      rcases lengths face hf with h | h <;> rw [h] <;> decide +kernel
    _ = _ := Finset.sum_boole _ _

section Graph
variable {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (C : G.EdgeColoring Color)
  (cubic : ∀ vertex : V, (incidentEdgeFinset G vertex).card = 3)
  (faces : Finset (OrbitFace data.toRotationSystem))
  (lengths : ∀ face ∈ faces,
    (orbitFaceDarts data.toRotationSystem face).card = 5 ∨
      (orbitFaceDarts data.toRotationSystem face).card = 6)
  (a b : Color)
  (boundary : ∀ edge : G.edgeSet,
    orbitFaceParityBoundaryLinearMap data.toRotationSystem
      (faceSetIndicator data faces) edge ≠ 0 → C edge = a ∨ C edge = b)

include cubic lengths boundary

/-- The actual boundary may have several alternating components. Its
support is derived to be a cycle system, rather than assumed to be a
separating simple cycle. -/
theorem even_pentagons : Even
    (faces.filter fun face => (orbitFaceDarts data.toRotationSystem face).card = 5).card := by
  let chain := orbitFaceParityBoundaryLinearMap data.toRotationSystem
    (faceSetIndicator data faces)
  have cycles := orbitFaceParityBoundaryLinearMap_mem_f2CycleSpace data
    (faceSetIndicator data faces)
  have evenSupport := even_scalarSupport_of_mem_f2CycleSpace_of_colorPair
    C chain cycles cubic boundary
  have zero := sum_eq_zero_of_even_scalarSupport chain evenSupport
  have count := perimeter_parity data.toRotationSystem faces lengths
  change (∑ edge : G.edgeSet, chain edge) = _ at count
  exact ZMod.natCast_eq_zero_iff_even.mp (count.symm.trans zero)

/-- A marked pentagon enclosed by a bichromatic boundary cannot be the
only pentagon there. The second face is an actual distinct quotient face. -/
theorem another_pentagon (marked : OrbitFace data.toRotationSystem)
    (inside : marked ∈ faces) (pentagon : (orbitFaceDarts data.toRotationSystem marked).card = 5) :
    ∃ other ∈ faces, other ≠ marked ∧
      (orbitFaceDarts data.toRotationSystem other).card = 5 := by
  have parity := even_pentagons data C cubic faces lengths a b boundary
  by_contra none
  have only : (faces.filter fun face =>
      (orbitFaceDarts data.toRotationSystem face).card = 5) = {marked} := by
    ext face
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · intro h
      by_contra different
      exact none ⟨face,h.1,different,h.2⟩
    · rintro rfl
      exact ⟨inside,pentagon⟩
  rw [only,Finset.card_singleton] at parity
  exact (by decide : ¬ Even 1) parity

end Graph

section Cycle
open GoertzelV24PrimalCycleFacialBond GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceBoundaryLinearAlgebra GoertzelV24TwoEdgeCutMinimality

variable {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

private theorem boundary_supported (data : Data G) (C : G.EdgeColoring Color)
    {vertex : V} (walk : G.Walk vertex vertex) (a b : Color)
    (colours : ∀ edge : G.edgeSet, edge.val ∈ walk.edges → C edge = a ∨ C edge = b)
    (twoSided : OrbitFacesTwoSided data.toRotationSystem)
    (faces : Finset (OrbitFace data.toRotationSystem))
    (separating : ∀ dart : data.toRotationSystem.D,
      (data.toRotationSystem.edgeOf dart).val ∈ walk.edges ↔
        ((dartOrbitFace data.toRotationSystem dart ∈ faces ∧
            dartOrbitFace data.toRotationSystem (data.toRotationSystem.alpha dart) ∉ faces) ∨
          (dartOrbitFace data.toRotationSystem dart ∉ faces ∧
            dartOrbitFace data.toRotationSystem (data.toRotationSystem.alpha dart) ∈ faces))) :
    ∀ edge : G.edgeSet, orbitFaceParityBoundaryLinearMap data.toRotationSystem
      (faceSetIndicator data faces) edge ≠ 0 → C edge = a ∨ C edge = b := by
  intro edge ne
  have binary : ∀ x : F2, x ≠ 0 → x = 1 := by decide +kernel
  have one := binary _ ne
  rw [orbitFaceParityBoundaryLinearMap_eq_orbitFaceBoundaryLinearMap
    data.toRotationSystem twoSided] at one
  obtain ⟨dart,hdart⟩ := data.toRotationSystem.dartsOn_nonempty edge
  have original : data.toRotationSystem.edgeOf dart = edge :=
    (data.toRotationSystem.mem_dartsOn).mp hdart
  rw [← original] at one
  have across := (faceSetBoundary_apply_eq_one_iff_separates data twoSided faces dart).mp one
  apply colours edge
  simpa only [original] using (separating dart).mpr across

/-- A genuine alternating source cycle supplies connected facial sides.
Whichever side contains a specified pentagon contains another pentagon.
No region or useful colouring exchange is supplied as a hypothesis. -/
theorem cycle_encloses_another_pentagon
    (data : Data G) (C : G.EdgeColoring Color)
    (ambient : BridgelessSphericalCubicMapData data.toRotationSystem)
    (twoSided : OrbitFacesTwoSided data.toRotationSystem)
    (lengths : ∀ face : OrbitFace data.toRotationSystem,
      (orbitFaceDarts data.toRotationSystem face).card = 5 ∨
        (orbitFaceDarts data.toRotationSystem face).card = 6)
    {vertex : V} (walk : G.Walk vertex vertex) (cycle : walk.IsCycle)
    (a b : Color)
    (colours : ∀ edge : G.edgeSet, edge.val ∈ walk.edges → C edge = a ∨ C edge = b)
    (marked : OrbitFace data.toRotationSystem)
    (pentagon : (orbitFaceDarts data.toRotationSystem marked).card = 5) :
    ∃ faces : Finset (OrbitFace data.toRotationSystem),
      marked ∈ faces ∧
      ((orbitFaceDualGraph data).induce {face | face ∈ faces}).Connected ∧
      ((orbitFaceDualGraph data).induce {face | face ∉ faces}).Connected ∧
      (∀ dart : data.toRotationSystem.D,
        (data.toRotationSystem.edgeOf dart).val ∈ walk.edges ↔
          ((dartOrbitFace data.toRotationSystem dart ∈ faces ∧
              dartOrbitFace data.toRotationSystem (data.toRotationSystem.alpha dart) ∉ faces) ∨
            (dartOrbitFace data.toRotationSystem dart ∉ faces ∧
              dartOrbitFace data.toRotationSystem (data.toRotationSystem.alpha dart) ∈ faces))) ∧
      Even (faces.filter fun face => (orbitFaceDarts data.toRotationSystem face).card = 5).card ∧
      ∃ other ∈ faces, other ≠ marked ∧
        (orbitFaceDarts data.toRotationSystem other).card = 5 := by
  obtain ⟨first,separating,inside,outside⟩ :=
    exists_faceSet_bond_of_isCycle data ambient twoSided walk cycle
  have chosen : ∃ faces : Finset (OrbitFace data.toRotationSystem),
      marked ∈ faces ∧
      ((orbitFaceDualGraph data).induce {face | face ∈ faces}).Connected ∧
      ((orbitFaceDualGraph data).induce {face | face ∉ faces}).Connected ∧
      (∀ dart : data.toRotationSystem.D,
        (data.toRotationSystem.edgeOf dart).val ∈ walk.edges ↔
          ((dartOrbitFace data.toRotationSystem dart ∈ faces ∧
              dartOrbitFace data.toRotationSystem (data.toRotationSystem.alpha dart) ∉ faces) ∨
            (dartOrbitFace data.toRotationSystem dart ∉ faces ∧
              dartOrbitFace data.toRotationSystem (data.toRotationSystem.alpha dart) ∈ faces))) := by
    by_cases h : marked ∈ first
    · exact ⟨first,h,inside,outside,separating⟩
    · refine ⟨firstᶜ,?_,?_,?_,?_⟩
      · simpa only [Finset.mem_compl] using h
      · have same : {face | face ∈ firstᶜ} = {face | face ∉ first} := by
          ext face
          simp only [Set.mem_ofPred_eq,Finset.mem_compl]
        rw [same]
        exact outside
      · have same : {face | face ∉ firstᶜ} = {face | face ∈ first} := by
          ext face
          simp only [Set.mem_ofPred_eq,Finset.mem_compl,not_not]
        rw [same]
        exact inside
      · intro dart
        rw [separating dart]
        simp only [Finset.mem_compl,not_not]
        tauto
  obtain ⟨faces,markedInside,connectedInside,connectedOutside,cut⟩ := chosen
  have cubic := incidentEdgeFinset_card_eq_three_of_toRotationSystem_isCubic
    data ambient.spherical.cubic
  have boundary := boundary_supported data C walk a b colours twoSided faces cut
  have localLengths := fun face (_ : face ∈ faces) => lengths face
  exact ⟨faces,markedInside,connectedInside,connectedOutside,cut,
    even_pentagons data C cubic faces localLengths a b boundary,
    another_pentagon data C cubic faces localLengths a b boundary marked markedInside pentagon⟩

end Cycle
end
end Mettapedia.GraphTheory.FourColor.AlternatingFaceRegionParity
