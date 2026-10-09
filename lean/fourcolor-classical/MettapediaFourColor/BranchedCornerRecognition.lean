import MettapediaFourColor.MixedDiamondFaceReduction
import Mettapedia.GraphTheory.FourColor.BranchedCornerOpen

/-! # Exact reuse of mixed-diamond recognition at the branched corner

The thirteen-vertex branched patch is the existing mixed diamond after an
explicit change of vertices, internal darts and ordered ports. Every edge
pair and cyclic star is preserved. The existing facial recognition and
thirteen-to-five reduction therefore apply to this representation under
their original hypotheses. This does not supply the face pattern from a
general stopped construction or establish another catalogue reduction.
-/

namespace FourColor.BranchedCornerRecognition

open Mettapedia.GraphTheory.FourColor
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData

def vertices : Fin 13 ≃ Fin 13 where
  toFun := ![0,10,9,8,12,7,6,5,4,3,2,1,11]
  invFun := ![0,11,10,9,8,7,6,5,3,2,1,12,4]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def interiors : BranchedCornerDual.Interior ≃ Fin 32 where
  toFun d := (![0,25,26,21,23,18,20,29,30,16,17,15,14,13,12,10,
    9,8,7,6,5,3,2,1,22,4,19,11,24,28,31,27] : Fin 32 → Fin 32)
    ⟨2*d.1.val + if d.2 then 1 else 0, by cases d.2 <;> simp <;> omega⟩
  invFun i := (![ (0,false),(11,true),(11,false),(10,true),(12,true),
    (10,false),(9,true),(9,false),(8,true),(8,false),(7,true),(13,true),
    (7,false),(6,true),(6,false),(5,true),(4,true),(5,false),(2,true),
    (13,false),(3,false),(1,true),(12,false),(2,false),(14,false),
    (0,true),(1,false),(15,true),(14,true),(3,true),(4,false),(15,false)] :
    Fin 32 → BranchedCornerDual.Interior) i
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def ports : Fin 7 ≃ Fin 7 where
  toFun := ![5,4,3,2,1,0,6]
  invFun := ![5,4,3,2,1,0,6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Complete incidence and rotation preservation, with the boundary change
kept explicitly rather than treating the two port orders as identical. -/
def iso : OpenTangleIsomorphism.Iso BranchedCornerOpen.openPatch
    MixedDiamondPatch.Tangle.piece where
  vertex := vertices
  interior := interiors
  boundary := ports
  alpha := by decide +kernel
  vert := by decide +kernel
  rotation := by decide +kernel

theorem boundary_order : ∀ p, iso.boundary p = (![5,4,3,2,1,0,6] : Fin 7 → Fin 7) p :=
  by decide +kernel

open SimpleGraphDartRotation
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24TwoEdgeCutMinimality GoertzelV24WeightedOrbitFaceCorridor
open GoertzelV24MinimalFaceSize GoertzelV24VertexSideOpenTangle
open GoertzelV24DeletedRegionRotationSplice

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

local instance branchedRecognitionEdgeFintype : Fintype G.edgeSet := SimpleGraph.fintypeEdgeSet G
local instance branchedRecognitionEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

variable (rotation : Data G) (root : G.Dart) (hfaces : MixedDiamond.FaceLengths rotation root)
  (h : BridgelessSphericalCubicMapData rotation.toRotationSystem)
  (hminimum : OrbitFaceMinimumFive rotation.toRotationSystem)
  (hinternal : CubicDualInternallySixConnected G)

/-- The existing facial theorem supplies every vertex and outgoing port of
the literal branched patch. The local face-pattern premise remains visible. -/
def recognized : OpenTangleIsomorphism.Iso BranchedCornerOpen.openPatch
    (ofVertexSide rotation.toRotationSystem (MixedDiamondPatch.Tangle.Recognition.keep rotation root)
      (MixedDiamondPatch.Tangle.Recognition.rootIn rotation root
        (MixedDiamondPatch.Tangle.FaceRecognition.cubic rotation h) hfaces)) := by
  let R := MixedDiamondPatch.Tangle.FaceRecognition.recognized rotation root hfaces h hminimum hinternal
  refine { vertex := iso.vertex.trans R.vertex
           interior := iso.interior.trans R.interior
           boundary := iso.boundary.trans R.boundary
           alpha := ?_, vert := ?_, rotation := ?_ }
  · intro i
    simp only [Equiv.trans_apply]
    rw [iso.alpha, R.alpha]
  · intro d
    simp only [Equiv.trans_apply]
    rw [iso.vert, R.vert]
    cases d <;> rfl
  · intro d
    have combined : ∀ x,
        Equiv.sumCongr (iso.interior.trans R.interior) (iso.boundary.trans R.boundary) x =
          R.darts (iso.darts x) := by intro x; cases x <;> rfl
    simp only [combined]
    exact (congrArg R.darts (iso.rotation d)).trans (R.rotation (iso.darts d))

/-- Recognition in the branched representation and the previously proved
strict reduction are jointly available in the same actual source map. -/
theorem recognized_strict_reduction (htwo : OrbitFacesTwoSided rotation.toRotationSystem) :
    Nonempty (OpenTangleIsomorphism.Iso BranchedCornerOpen.openPatch
      (ofVertexSide rotation.toRotationSystem
        (MixedDiamondPatch.Tangle.Recognition.keep rotation root)
        (MixedDiamondPatch.Tangle.Recognition.rootIn rotation root
          (MixedDiamondPatch.Tangle.FaceRecognition.cubic rotation h) hfaces))) ∧
      Fintype.card ({v : V // deletedRegionKeep
        (MixedDiamondPatch.Tangle.Recognition.deleted rotation root) v} ⊕ Fin 5) + 8 =
        Fintype.card V ∧
      Fintype.card ({v : V // deletedRegionKeep
        (MixedDiamondPatch.Tangle.Recognition.deleted rotation root) v} ⊕ Fin 5) <
        Fintype.card V ∧
      BridgelessSphericalCubicMapData
        (MixedDiamondPatch.Tangle.FaceReduction.smaller rotation root hfaces h hminimum hinternal) ∧
      (RotationSystemTaitColorable
        (MixedDiamondPatch.Tangle.FaceReduction.smaller rotation root hfaces h hminimum hinternal) →
        RotationSystemTaitColorable rotation.toRotationSystem) := by
  exact ⟨⟨recognized rotation root hfaces h hminimum hinternal⟩,
    MixedDiamondPatch.Tangle.FaceReduction.strict_reduction_of_face_pattern
      rotation root hfaces h hminimum hinternal htwo⟩

end
end FourColor.BranchedCornerRecognition
