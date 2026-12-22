import Mettapedia.GraphTheory.FourColor.GoertzelV24PlanarBondBoundaryOrder
import Mettapedia.GraphTheory.FourColor.GoertzelV24CutTransitionFaceCount
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSystemPrimalGeometryTransport
import Mettapedia.GraphTheory.FourColor.L0NativeCyclicCutLowerBound

/-! # The actual face budget around a connected spherical cyclic cut

Connected complementary shores give a unique retained occurrence on
each touched quotient face. The existing exact crossing-face equivalence
then counts these faces by the literal cut width. Facial lengths at most
six bound their total perimeter and the sum after removing two crossing
occurrences per face.

The numerical excess is not identified with a new inward cut here.
Peeling a cyclic three- or four-cut, or excluding those cuts, remains a
separate geometric obligation.
-/

namespace Mettapedia.GraphTheory.FourColor.CyclicCutFaceBudget

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open GoertzelV24RotationVertexCutProfile GoertzelV24DeletedRegionRotationSplice
open GoertzelV24ComplementaryRegionBoundaryOrder GoertzelV24PlanarBondBoundaryOrder
open GoertzelV24CutTransitionFaceCount

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def deleted (cut : SmallCyclicEdgeCut G) : Finset V := by
  classical
  exact Finset.univ.filter cut.side

def faces (data : Data G) (cut : SmallCyclicEdgeCut G) :
    Finset (OrbitFace data.toRotationSystem) :=
  cutSideTransitionFaces data.toRotationSystem (deleted cut)

/-- Literal endpoint computation recovers this very cut, not just another
support with the same cardinality. -/
theorem crossing_eq (data : Data G) (cut : SmallCyclicEdgeCut G) :
    vertexSetCrossingEdges data.toRotationSystem (deleted cut) = cut.edgeCut := by
  classical
  ext e
  rw [mem_simpleGraph_vertexSetCrossingEdges_iff]
  simpa only [deleted, Finset.mem_filter, Finset.mem_univ, true_and] using (cut.hcut_eq e).symm

/-- A connected spherical bond touches exactly as many actual quotient
faces as it has crossing edges. -/
theorem face_count (data : Data G)
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem)
    (cut : SmallCyclicEdgeCut G)
    (inside : (G.induce {v | cut.side v}).Connected)
    (outside : (G.induce {v | ¬ cut.side v}).Connected) :
    (faces data cut).card = cut.edgeCut.card := by
  classical
  have primal := sphere.primalConnected
  have connected : G.Connected := by
    simpa only [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
      using primal
  have dual := orbitFaceInteriorDual_connected data.toRotationSystem sphere.spherical.cubic
    primal sphere.vertexRotationCyclic
  have keptSet : {v : V | deletedRegionKeep (deleted cut) v} = {v | ¬ cut.side v} := by
    ext v
    simp [deletedRegionKeep, deleted]
  have removedSet : {v : V | ¬ deletedRegionKeep (deleted cut) v} = {v | cut.side v} := by
    ext v
    simp [deletedRegionKeep, deleted]
  have retained : (G.induce {v | deletedRegionKeep (deleted cut) v}).Connected := by
    rw [keptSet]
    exact outside
  have removed : (G.induce {v | ¬ deletedRegionKeep (deleted cut) v}).Connected := by
    rw [removedSet]
    exact inside
  have unique := cutFacesHaveUniqueRetainedBoundaryDart_of_connected_sides data (deleted cut)
    sphere.spherical two dual connected retained removed
  have count := card_cutSideTransitionFaces_eq_crossingEdges_of_unique
    data.toRotationSystem (deleted cut) unique
  rw [crossing_eq] at count
  exact count

/-- Each touched face has exactly two actual crossing dart occurrences.
This supplies the literal meaning of subtracting two per face. -/
theorem face_crossings (data : Data G)
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem)
    (cut : SmallCyclicEdgeCut G)
    (inside : (G.induce {v | cut.side v}).Connected)
    (outside : (G.induce {v | ¬ cut.side v}).Connected)
    (face : OrbitFace data.toRotationSystem) (touched : face ∈ faces data cut) :
    (orbitFaceSideTransitionDarts data.toRotationSystem
      (deletedRegionKeep (deleted cut)) face).card = 2 := by
  have count := face_count data sphere two cut inside outside
  have same : (vertexSetCrossingEdges data.toRotationSystem (deleted cut)).card ≤
      (cutSideTransitionFaces data.toRotationSystem (deleted cut)).card := by
    rw [crossing_eq]
    exact Nat.le_of_eq count.symm
  have atMost := cutFacesHaveAtMostTwoTransitions_of_crossingEdges_le_touchedFaces
    data.toRotationSystem (deleted cut) same
  have lower := two_le_card_orbitFaceSideTransitionDarts_of_mem
    data.toRotationSystem (deleted cut) face touched
  obtain ⟨d, rfl⟩ := exists_dartOrbitFace_eq data.toRotationSystem face
  have upper := atMost d
  rw [← orbitFaceSideTransitionDarts_dartOrbitFace] at upper
  omega

/-- At facial length at most six, the actual touched-face perimeter is
at most six times the cut width. Removing two occurrences from each
touched face leaves a numerical budget at most four times that width. -/
theorem perimeter_budget (data : Data G)
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem)
    (lengths : ∀ d, (data.toRotationSystem.faceOrbit d).card ≤ 6)
    (cut : SmallCyclicEdgeCut G)
    (inside : (G.induce {v | cut.side v}).Connected)
    (outside : (G.induce {v | ¬ cut.side v}).Connected) :
    (faces data cut).card = cut.edgeCut.card ∧
      (∑ face ∈ faces data cut, (orbitFaceDarts data.toRotationSystem face).card) ≤
        6 * cut.edgeCut.card ∧
      (∑ face ∈ faces data cut, ((orbitFaceDarts data.toRotationSystem face).card - 2)) ≤
        4 * cut.edgeCut.card := by
  classical
  have count := face_count data sphere two cut inside outside
  have bound (face : OrbitFace data.toRotationSystem) :
      (orbitFaceDarts data.toRotationSystem face).card ≤ 6 := by
    obtain ⟨d, rfl⟩ := exists_dartOrbitFace_eq data.toRotationSystem face
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact lengths d
  refine ⟨count, ?_, ?_⟩
  · calc
      _ ≤ ∑ _face ∈ faces data cut, 6 := Finset.sum_le_sum (fun face _ => bound face)
      _ = 6 * cut.edgeCut.card := by simp [count, Nat.mul_comm]
  · calc
      _ ≤ ∑ _face ∈ faces data cut, 4 := Finset.sum_le_sum (fun face _ => by
        have h := bound face
        omega)
      _ = 4 * cut.edgeCut.card := by simp [count, Nat.mul_comm]

def pentagons (data : Data G) (cut : SmallCyclicEdgeCut G) :
    Finset (OrbitFace data.toRotationSystem) := by
  classical
  exact (faces data cut).filter fun face =>
    (orbitFaceDarts data.toRotationSystem face).card = 5

/-- In the pentagonal/hexagonal source, each touched pentagon consumes one
unit of the perimeter budget. Both equalities retain actual face counts;
they do not assert existence of an inward peeled cut. -/
theorem pentagon_balance (data : Data G)
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem)
    (lengths : ∀ d, (data.toRotationSystem.faceOrbit d).card = 5 ∨
      (data.toRotationSystem.faceOrbit d).card = 6)
    (cut : SmallCyclicEdgeCut G)
    (inside : (G.induce {v | cut.side v}).Connected)
    (outside : (G.induce {v | ¬ cut.side v}).Connected) :
    (∑ face ∈ faces data cut, (orbitFaceDarts data.toRotationSystem face).card) +
        (pentagons data cut).card = 6 * cut.edgeCut.card ∧
      (∑ face ∈ faces data cut, ((orbitFaceDarts data.toRotationSystem face).card - 2)) +
        (pentagons data cut).card = 4 * cut.edgeCut.card := by
  classical
  have count := face_count data sphere two cut inside outside
  have kind (face : OrbitFace data.toRotationSystem) :
      (orbitFaceDarts data.toRotationSystem face).card = 5 ∨
        (orbitFaceDarts data.toRotationSystem face).card = 6 := by
    obtain ⟨d, rfl⟩ := exists_dartOrbitFace_eq data.toRotationSystem face
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact lengths d
  constructor
  · calc
      _ = ∑ face ∈ faces data cut, ((orbitFaceDarts data.toRotationSystem face).card +
          if (orbitFaceDarts data.toRotationSystem face).card = 5 then 1 else 0) := by
            simp [Finset.sum_add_distrib, pentagons]
      _ = ∑ _face ∈ faces data cut, 6 := by
        apply Finset.sum_congr rfl
        intro face _
        rcases kind face with h | h <;> simp [h]
      _ = 6 * cut.edgeCut.card := by simp [count, Nat.mul_comm]
  · calc
      _ = ∑ face ∈ faces data cut, (((orbitFaceDarts data.toRotationSystem face).card - 2) +
          if (orbitFaceDarts data.toRotationSystem face).card = 5 then 1 else 0) := by
            simp [Finset.sum_add_distrib, pentagons]
      _ = ∑ _face ∈ faces data cut, 4 := by
        apply Finset.sum_congr rfl
        intro face _
        rcases kind face with h | h <;> simp [h]
      _ = 4 * cut.edgeCut.card := by simp [count, Nat.mul_comm]

section Native

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open L0SewnCircuitCount L0ShoreBoundary
open GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24RotationSystemPrimalGeometryTransport

variable {W I : Type} [Fintype W] [Fintype I] [DecidableEq W] [DecidableEq I]
    (O : OpenTangleData W I (Fin 6)) (simple : Function.Injective (source O).endpoints)

local instance sourceAdj : DecidableRel (rotationPrimalGraph (source O)).Adj := Classical.decRel _
local instance sourceEdges : Fintype (rotationPrimalGraph (source O)).edgeSet :=
  (rotationPrimalGraph (source O)).fintypeEdgeSet

abbrev nativeData := graphData (source O) simple

/-- Native admission and the actual minimum supplier give the face budget
for that same minimum cut. No cycle-five premise or favourable replacement
shore is used. -/
theorem native_minimum_budget
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (two : OrbitFacesTwoSided (source O))
    (lengths : ∀ d, ((source O).faceOrbit d).card = 5 ∨ ((source O).faceOrbit d).card = 6)
    (given : SmallCyclicEdgeCut (rotationPrimalGraph (source O))) :
    ∃ cut : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
      (∀ other : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
        cut.edgeCut.card ≤ other.edgeCut.card) ∧
      (cut.edgeCut.card = 3 ∨ cut.edgeCut.card = 4) ∧
      (faces (nativeData O simple) cut).card = cut.edgeCut.card ∧
      (∀ face ∈ faces (nativeData O simple) cut,
        (orbitFaceSideTransitionDarts (nativeData O simple).toRotationSystem
          (deletedRegionKeep (deleted cut)) face).card = 2) ∧
      (∑ face ∈ faces (nativeData O simple) cut,
        (orbitFaceDarts (nativeData O simple).toRotationSystem face).card) +
        (pentagons (nativeData O simple) cut).card = 6 * cut.edgeCut.card ∧
      (∑ face ∈ faces (nativeData O simple) cut,
        ((orbitFaceDarts (nativeData O simple).toRotationSystem face).card - 2)) +
        (pentagons (nativeData O simple) cut).card = 4 * cut.edgeCut.card := by
  classical
  obtain ⟨cut, minimum, card, inside, outside, _⟩ :=
    L0NativeCyclicCutLowerBound.minimum_cut_geometry O three sphere simple given
  let data := nativeData O simple
  have backed : BridgelessSphericalCubicMapData data.toRotationSystem :=
    RotationSystemExactTransport.mapClass (source O) data.toRotationSystem
      (primalDartEquiv (source O) simple) (Equiv.refl (W ⊕ Fin 4))
      (primalDartEquiv_alpha (source O) simple) (fun _ => rfl)
      (primalDartEquiv_rho (source O) simple) sphere
  have backedTwo : OrbitFacesTwoSided data.toRotationSystem :=
    RotationSystemExactTransport.twoSided (source O) data.toRotationSystem
      (primalDartEquiv (source O) simple) (primalDartEquiv_alpha (source O) simple)
      (primalDartEquiv_rho (source O) simple) two
  have backedLengths (d : data.toRotationSystem.D) :
      (data.toRotationSystem.faceOrbit d).card = 5 ∨
        (data.toRotationSystem.faceOrbit d).card = 6 := by
    obtain ⟨x, rfl⟩ := (primalDartEquiv (source O) simple).surjective d
    rw [graphData_faceOrbit_card_eq]
    exact lengths x
  exact ⟨cut, minimum, card, face_count data backed backedTwo cut inside outside,
    (fun face touched => face_crossings data backed backedTwo cut inside outside face touched),
    pentagon_balance data backed backedTwo backedLengths cut inside outside⟩

end Native
end
end Mettapedia.GraphTheory.FourColor.CyclicCutFaceBudget
