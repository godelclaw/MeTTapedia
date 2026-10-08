import Mettapedia.GraphTheory.FourColor.ThreeStepCutRow

/-!
# Reduction from an actual three-step boundary cut

A simple ordered cut, its facial arcs and hexagonal output faces construct
two complete rows. Replacing them by the shifted boundary wiring removes
exactly four times the width. In a bridgeless spherical cubic map with
five/six-sided faces, the replacement remains in the induction class and
every replacement colouring reconstructs the original, retaining all
exterior dart colours.

This supplies one geometric coverage branch. It does not show that every
map has such a cut, or that its replacement supplies a second cut.
-/

namespace Mettapedia.GraphTheory.FourColor.ThreeStepCutRow.Cut

open GoertzelV24OpenTangleComposition ZigzagRing PhysicalForkCodeFaces
open GoertzelV24TwoEdgeCutMinimality GoertzelV24RotationCutDartDecomposition
open GoertzelV24OpenTangleComposition.OpenTangleData

noncomputable section
universe u
attribute [local instance] Classical.propDecidable tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {RS : RotationSystem.{u,u,u} V E} {k : ℕ} [NeZero k] {inner : V → Prop}
  (C : Cut RS k inner) (hC : Cubic3 RS)
  (short : ∀ d : RS.D, (RS.faceOrbit d).card = 5 ∨ (RS.faceOrbit d).card = 6)
  (hex : ∀ i : Fin k, (RS.faceOrbit (C.dart (.inr (.inr i)))).card = 6)

/-- The successor and its boundary matching are derived from ambient faces. -/
def twoRows : TubeSlab.SlabOf RS (tube k 1).data inner :=
  (C.row hC short).twoRowSlab hC (C.row_rotation hC short) hex
    ((C.row hC short).collarShortFaces_of_all short)

theorem twoRows_rotation : (C.twoRows hC short hex).RotationCompatible :=
  (C.row hC short).twoRowSlab_rotation hC (C.row_rotation hC short) hex
    ((C.row hC short).collarShortFaces_of_all short)

/-- Exact vertex accounting, independent of a colouring. -/
theorem vertex_loss : Fintype.card V =
    Fintype.card {v : V // (C.twoRows hC short hex).outsideKeep v} + 4 * k :=
  (C.twoRows hC short hex).wire_vertex_loss

variable (ambient : BridgelessSphericalCubicMapData RS)

/-- Complete exterior shores are a consequence of the short facial closures. -/
def shores : ShiftedWiring.Geometry.TwoShores k (C.twoRows hC short hex).wireExterior :=
  (C.twoRows hC short hex).wireTwoShores (C.twoRows_rotation hC short hex)
    (fun p => short ((C.twoRows hC short hex).outsidePort p).1.1) ambient.primalConnected

/-- The literal smaller graph, with the original exterior vertices. -/
def smaller :=
  (C.twoRows hC short hex).wireShortened (C.shores hC short hex ambient)

/-- The geometric branch supplies strict descent and induction-class preservation. -/
theorem reduction (hk : 3 ≤ k) :
    Fintype.card {v : V // (C.twoRows hC short hex).outsideKeep v} < Fintype.card V ∧
      BridgelessSphericalCubicMapData (C.smaller hC short hex ambient) ∧
      (RotationSystemTaitColorable (C.smaller hC short hex ambient) →
        RotationSystemTaitColorable RS) :=
  (C.twoRows hC short hex).wire_reduction_of_short_end_faces hk
    (C.twoRows_rotation hC short hex)
    (fun p => short ((C.twoRows hC short hex).outsidePort p).1.1) ambient

/-- Every induction colouring lifts; the entire shared exterior stays fixed. -/
theorem reconstruct (hk : 3 ≤ k)
    (c : (C.smaller hC short hex ambient).EdgeColoring Color)
    (hc : (C.smaller hC short hex ambient).IsTaitEdgeColoring c) :
    ∃ result : RS.EdgeColoring Color, RS.IsTaitEdgeColoring result ∧
      ∀ d, result (RS.edgeOf ((C.twoRows hC short hex).exteriorDart
        (boundaryReindexDartEquiv (C.twoRows hC short hex).outsideBoundaryEquiv d))) =
        c ((C.smaller hC short hex ambient).edgeOf d) :=
  (C.twoRows hC short hex).wire_reconstruct hk (C.shores hC short hex ambient) c hc

variable {G : SimpleGraph V} [DecidableRel G.Adj]
local instance : Fintype G.edgeSet := SimpleGraph.fintypeEdgeSet G
local instance : DecidableEq G.edgeSet := Subtype.instDecidableEq

/-- A minimal counterexample cannot supply this raw geometric cut and hexagonal seam. -/
theorem no_hexagonal_cut (hk : 3 ≤ k) (rotation : SimpleGraphDartRotation.Data G)
    (minimal : GraphBackedVertexMinimalTaitCounterexample rotation)
    (short : ∀ d : rotation.toRotationSystem.D,
      (rotation.toRotationSystem.faceOrbit d).card = 5 ∨
      (rotation.toRotationSystem.faceOrbit d).card = 6)
    {inner : V → Prop} (C : Cut rotation.toRotationSystem k inner)
    (hex : ∀ i : Fin k,
      (rotation.toRotationSystem.faceOrbit (C.dart (.inr (.inr i)))).card = 6) : False := by
  let hC := cubic3_of _ minimal.spherical.cubic minimal.vertexRotationCyclic
  exact (C.row hC short).no_hexagonal_seam hk rotation minimal short
    (C.row_rotation hC short) hex

end
end Mettapedia.GraphTheory.FourColor.ThreeStepCutRow.Cut
