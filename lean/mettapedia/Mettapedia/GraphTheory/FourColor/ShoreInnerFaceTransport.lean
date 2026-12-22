import Mettapedia.GraphTheory.FourColor.L0NativeMinimumPerimeter

/-! # Original facial periods away from the actual port boundary

All boundary stubs lie on the selected capped port face. Every other
retained face therefore uses only internal incidences. Its steps are
unchanged source facial steps, and its full facial period is preserved.
The native boundary witness supplies the selected face; no interior-face
classification is assumed at the representation boundary.
-/

namespace Mettapedia.GraphTheory.FourColor.ShoreInnerFaceTransport

open Equiv Equiv.Perm _root_.SimpleGraph SimpleGraphDartRotation InducedShoreRotation
open GoertzelV24RotationCutDartDecomposition GoertzelV24RetainedRegionBoundaryOrder
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open L0NativeMinimumPerimeter

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Capped

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (RS : RotationSystem V E) (keep : V → Prop)

/-- A capped face different from the common port face contains no stub.
This retains the actual retained darts and their common root. -/
theorem internal_away_from_ports
    (reference : BoundaryDart RS keep)
    (cofacial : ∀ port : BoundaryDart RS keep,
      (retainedCappedFacePerm RS keep).SameCycle reference.val port.val)
    (root : RetainedDart RS keep)
    (away : ¬ (retainedCappedFacePerm RS keep).SameCycle reference.val root)
    (d : RetainedDart RS keep)
    (onFace : (retainedCappedFacePerm RS keep).SameCycle root d) :
    keep (RS.vertOf (RS.alpha d.val)) := by
  by_contra outside
  exact away ((cofacial ⟨d, outside⟩).trans onFace.symm)

end Capped

section GraphBacked

variable {W : Type} [Fintype W] [DecidableEq W]
    {G : _root_.SimpleGraph W} [DecidableRel G.Adj]
    (data : Data G) (side : Set W)

local instance graphEdges : Fintype G.edgeSet := G.fintypeEdgeSet

/-- Away from the common capped port face, the actual retained face has
the original source period. The proof compares complete facial cycles
through an injective map commuting with every step on that cycle. -/
theorem face_length_away (outer root : LiteralDart data side)
    (reference : BoundaryDart data.toRotationSystem (· ∈ side))
    (cofacial : ∀ port : BoundaryDart data.toRotationSystem (· ∈ side),
      (retainedCappedFacePerm data.toRotationSystem (· ∈ side)).SameCycle reference.val port.val)
    (away : ¬ (retainedCappedFacePerm data.toRotationSystem (· ∈ side)).SameCycle reference.val
      (RetainedShoreFaceReturn.internalEquiv data side root).val) :
    ((literal data side outer).faceOrbit root).card =
      (data.toRotationSystem.faceOrbit root.val).card := by
  apply GoertzelV24OrderedCutFaceOrbit.card_sameCycle_eq_of_injective_map_apply
    (literal data side outer).phi data.toRotationSystem.phi
    Subtype.val Subtype.val_injective root
  intro d onFace
  let current := (RetainedShoreFaceReturn.internalEquiv data side d).val
  have capped : (retainedCappedFacePerm data.toRotationSystem (· ∈ side)).SameCycle
      (RetainedShoreFaceReturn.internalEquiv data side root).val current :=
    (RetainedShoreFaceReturn.same_face_iff data side outer root d).mp onFace
  have next : (retainedCappedFacePerm data.toRotationSystem (· ∈ side)).SameCycle
      (RetainedShoreFaceReturn.internalEquiv data side root).val
      (retainedCappedFacePerm data.toRotationSystem (· ∈ side) current) :=
    capped.trans ⟨1, by simp⟩
  have inside := internal_away_from_ports data.toRotationSystem (· ∈ side) reference cofacial
    _ away _ next
  have kept := (mem_keep_dart side
    (retainedCappedFacePerm data.toRotationSystem (· ∈ side) current).val).mpr
      ⟨(retainedCappedFacePerm data.toRotationSystem (· ∈ side) current).property, inside⟩
  have step := CappedPortFaceIncidence.internal_step data.toRotationSystem (· ∈ side) current
    (RetainedShoreFaceReturn.internalEquiv data side d).property
  rw [step] at kept
  exact EdgeShoreRotation.phi_step outer d kept

/-- The independently supplied native boundary identifies the face to
exclude. It supplies the common port orbit used by `face_length_away`. -/
theorem boundary_literal_face_length
    (boundary : BoundaryCycle data side)
    (reference : BoundaryDart data.toRotationSystem (· ∈ side))
    (d : LiteralDart data side)
    (different : ¬ (literal data side boundary.outer).phi.SameCycle
      ((dartEquiv data side).symm boundary.root) d) :
    ((literal data side boundary.outer).faceOrbit d).card =
      (data.toRotationSystem.faceOrbit d.val).card := by
  have fromReference := boundary.portFace reference
  apply face_length_away data side boundary.outer d reference
  · intro port
    exact fromReference.trans (boundary.portFace port).symm
  · intro same
    apply different
    apply (RetainedShoreFaceReturn.same_face_iff data side boundary.outer _ d).mpr
    exact fromReference.symm.trans same

/-- Every other actual induced-shore face has exactly the period of the
corresponding original source face, with its literal dart representative. -/
theorem boundary_induced_face_length
    (boundary : BoundaryCycle data side)
    (reference : BoundaryDart data.toRotationSystem (· ∈ side))
    (d : (G.induce side).Dart)
    (different : dartOrbitFace (inducedData data side boundary.outer).toRotationSystem d ≠
      dartOrbitFace (inducedData data side boundary.outer).toRotationSystem boundary.root) :
    ((inducedData data side boundary.outer).toRotationSystem.faceOrbit d).card =
      (data.toRotationSystem.faceOrbit ((dartEquiv data side).symm d).val).card := by
  let root := (dartEquiv data side).symm d
  have notBoundary : ¬ (literal data side boundary.outer).phi.SameCycle
      ((dartEquiv data side).symm boundary.root) root := by
    intro same
    have mapped := (RotationSystemExactTransport.sameFace_iff
      (literal data side boundary.outer) (inducedData data side boundary.outer).toRotationSystem
      (dartEquiv data side) (dart_alpha data side boundary.outer) (dart_rho data side boundary.outer)
      _ root).mp same
    simp only [root] at mapped
    exact different (Quotient.sound mapped.symm)
  have transport := RotationSystemExactTransport.faceOrbit_card
    (literal data side boundary.outer) (inducedData data side boundary.outer).toRotationSystem
    (dartEquiv data side) (dart_alpha data side boundary.outer) (dart_rho data side boundary.outer) root
  exact transport.symm.trans (boundary_literal_face_length data side boundary reference root notBoundary)

/-- Pentagon/hexagon periods on every induced face other than the actual
port-boundary face, rather than a facial-length assumption on a new map. -/
def InnerPentaHex (boundary : BoundaryCycle data side) : Prop :=
  ∀ d : (G.induce side).Dart,
    dartOrbitFace (inducedData data side boundary.outer).toRotationSystem d ≠
      dartOrbitFace (inducedData data side boundary.outer).toRotationSystem boundary.root →
    ((inducedData data side boundary.outer).toRotationSystem.faceOrbit d).card = 5 ∨
      ((inducedData data side boundary.outer).toRotationSystem.faceOrbit d).card = 6

theorem inner_pentahex_of_source
    (boundary : BoundaryCycle data side)
    (reference : BoundaryDart data.toRotationSystem (· ∈ side))
    (periods : ∀ d, (data.toRotationSystem.faceOrbit d).card = 5 ∨
      (data.toRotationSystem.faceOrbit d).card = 6) :
    InnerPentaHex data side boundary := by
  intro d different
  rw [boundary_induced_face_length data side boundary reference d different]
  exact periods _

end GraphBacked

section Native

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open L0SewnCircuitCount L0ShoreBoundary GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24RotationSystemPrimalGeometryTransport
open L0NativeMinimumFaceCycles
open scoped BigOperators

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (O : OpenTangleData V I (Fin 6))

local instance sourceAdj : DecidableRel (rotationPrimalGraph (source O)).Adj := Classical.decRel _
local instance sourceEdges : Fintype (rotationPrimalGraph (source O)).edgeSet :=
  (rotationPrimalGraph (source O)).fintypeEdgeSet

/-- Both actual minimum-shore cycles retain their joint length budget,
and every other facial period comes from the original pentagonal or
hexagonal source. The same cut supplies both independent boundary ports. -/
theorem native_minimum_inner_faces_of_minimum
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (simple : Function.Injective (source O).endpoints)
    (periods : ∀ d, ((source O).faceOrbit d).card = 5 ∨ ((source O).faceOrbit d).card = 6)
    (cut : SmallCyclicEdgeCut (rotationPrimalGraph (source O)))
    (minimum : ∀ other : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
      cut.edgeCut.card ≤ other.edgeCut.card) :
      (cut.edgeCut.card = 3 ∨ cut.edgeCut.card = 4) ∧
      ∃ left : BoundaryCycle (sourceData O simple) {v | cut.side v},
        ∃ right : BoundaryCycle (sourceData O simple) {v | ¬ cut.side v},
          left.walk.length + right.walk.length ≤
            ∑ face ∈ CyclicCutFaceBudget.faces (sourceData O simple) cut,
              ((orbitFaceDarts (sourceData O simple).toRotationSystem face).card - 2) ∧
          (∑ face ∈ CyclicCutFaceBudget.faces (sourceData O simple) cut,
              ((orbitFaceDarts (sourceData O simple).toRotationSystem face).card - 2)) ≤
            4 * cut.edgeCut.card ∧
          (left.walk.length ≤ 2 * cut.edgeCut.card ∨ right.walk.length ≤ 2 * cut.edgeCut.card) ∧
          InnerPentaHex (sourceData O simple) {v | cut.side v} left ∧
          InnerPentaHex (sourceData O simple) {v | ¬ cut.side v} right := by
  have upper (d : (source O).D) : ((source O).faceOrbit d).card ≤ 6 := by
    rcases periods d with h | h <;> omega
  obtain ⟨size, left, right, comparison, excess, short⟩ :=
    minimum_perimeters_of_minimum O three sphere simple upper cut minimum
  let data := sourceData O simple
  have backedPeriods (d : data.toRotationSystem.D) :
      (data.toRotationSystem.faceOrbit d).card = 5 ∨
        (data.toRotationSystem.faceOrbit d).card = 6 := by
    obtain ⟨x, rfl⟩ := (primalDartEquiv (source O) simple).surjective d
    rw [graphData_faceOrbit_card_eq]
    exact periods x
  have positive : 0 < cut.edgeCut.card := by rcases size with h | h <;> omega
  obtain ⟨port⟩ := RetainedShoreFaceReturn.cut_ports_nonempty data cut positive
  obtain ⟨opposite⟩ := RetainedShoreFaceReturn.cut_ports_nonempty data cut.compl positive
  exact ⟨size, left, right, comparison, excess, short,
    inner_pentahex_of_source data _ left port backedPeriods,
    inner_pentahex_of_source data _ right opposite backedPeriods⟩

/-- An arbitrary given cut supplies an edge-cardinality minimum; the
same-cut geometric theorem then retains all its observations. -/
theorem native_minimum_inner_faces
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (simple : Function.Injective (source O).endpoints)
    (periods : ∀ d, ((source O).faceOrbit d).card = 5 ∨ ((source O).faceOrbit d).card = 6)
    (given : SmallCyclicEdgeCut (rotationPrimalGraph (source O))) :
    ∃ cut : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
      (∀ other : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
        cut.edgeCut.card ≤ other.edgeCut.card) ∧
      (cut.edgeCut.card = 3 ∨ cut.edgeCut.card = 4) ∧
      ∃ left : BoundaryCycle (sourceData O simple) {v | cut.side v},
        ∃ right : BoundaryCycle (sourceData O simple) {v | ¬ cut.side v},
          left.walk.length + right.walk.length ≤
            ∑ face ∈ CyclicCutFaceBudget.faces (sourceData O simple) cut,
              ((orbitFaceDarts (sourceData O simple).toRotationSystem face).card - 2) ∧
          (∑ face ∈ CyclicCutFaceBudget.faces (sourceData O simple) cut,
              ((orbitFaceDarts (sourceData O simple).toRotationSystem face).card - 2)) ≤
            4 * cut.edgeCut.card ∧
          (left.walk.length ≤ 2 * cut.edgeCut.card ∨ right.walk.length ≤ 2 * cut.edgeCut.card) ∧
          InnerPentaHex (sourceData O simple) {v | cut.side v} left ∧
          InnerPentaHex (sourceData O simple) {v | ¬ cut.side v} right := by
  obtain ⟨cut, minimum, _⟩ :=
    L0NativeCyclicCutLowerBound.minimum_cut_geometry O three sphere simple given
  exact ⟨cut, minimum, native_minimum_inner_faces_of_minimum O three sphere simple periods cut minimum⟩

end Native
end
end Mettapedia.GraphTheory.FourColor.ShoreInnerFaceTransport
