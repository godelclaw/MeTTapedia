import MettapediaFourColor.LocalPortPetals
import MettapediaFourColor.LocalMinimalInput

/-!
# The ten darts supplied by a native degree profile

Dual vertex rotation is primal face advance. The boundary of the
contracted wheel and the port order used by the Kempe argument
therefore refer to the very same exterior positions.
-/
namespace FourColor.Augment.Local.Port.Dual.Crown.Native
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24MinimalFaceIntersections
open MinimalExceptionalEmbedding (graph rotation cyclic triangular triangle_facial)
open EvenWheelBoundaryReading (Index)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  (d : (graph D sm).Dart) (five : (graph D sm).degree d.fst = 0 + 5)
  (six : ∀ i : Index 0, (graph D sm).degree (EvenWheelIndependentHats.petal D sm d i) = 6)

abbrev dual := ActualDualRotation.darts D.toRotationSystem sm.facesTwoSided
  (pairwiseUniqueSharedInteriorEdges D sm)

include sm in
theorem simple (e f : G.Dart) (l : left D e = left D f) (r : outer D e = outer D f) :
    e = f :=
  (dual D sm).injective (SimpleGraph.Dart.ext _ _ (Prod.ext l r))

abbrev base (i : Fin 5) := EvenWheelBoundaryReading.base (rotation D sm) d
  (cyclic D sm) five (triangular D sm) (-i)

abbrev atPetal (i : Fin 5) (k : Fin 6) :=
  WheelNeighborhood.around (rotation D sm) (base D sm d five i) k.val

theorem read_turn {e : G.Dart} {i : Fin 5} {k : Fin 6}
    (eq : dual D sm e = atPetal D sm d five i k) :
    outer D e = slots d.fst (rimFace D sm d) (boundary D sm d five six) i k ∧
    outer D (advance D e) =
      slots d.fst (rimFace D sm d) (boundary D sm d five six) i (k+1) := by
  have t : dual D sm (advance D e) = (rotation D sm).vertexRotation (dual D sm e) :=
    (ActualDualRotation.data_step D.toRotationSystem sm.facesTwoSided
      (pairwiseUniqueSharedInteriorEdges D sm) e).symm
  have nx := WheelNeighborhood.around_next (rotation D sm) (base D sm d five i)
    (cyclic D sm) (n := 6) (six (-i)) (by decide) k
  rw [show WheelNeighborhood.next (by decide : 0 < 6) k = k+1 by rfl] at nx
  have eq' : dual D sm (advance D e) = atPetal D sm d five i (k+1) :=
    t.trans (eq.symm ▸ nx)
  exact ⟨(congrArg (fun r : (graph D sm).Dart => r.snd) eq).trans (read D sm d five six i k),
    (congrArg (fun r : (graph D sm).Dart => r.snd) eq').trans (read D sm d five six i _)⟩

theorem rosette : Rosette D d.fst (rimFace D sm d) (boundary D sm d five six) := by
  refine ⟨fun i => (EvenWheelBoundaryReading.petal_adjacent (rotation D sm) d
      (n := 0) (-i)).ne.symm,
    (EvenWheelBoundaryReading.petal_injective _ _ (cyclic D sm) five).comp neg_injective,
    boundary_far D sm d five six, boundary_separate D sm d five six,?_,?_,?_,?_⟩
  · intro i
    exact (EvenWheelBoundaryReading.petal_adjacent (rotation D sm) d (n := 0) (-i)).symm
  · intro e l
    have a : (graph D sm).Adj d.fst (outer D e) := ⟨e,l,rfl⟩
    obtain ⟨i,t⟩ := WheelNeighborhood.covers (rotation D sm) d (cyclic D sm) five a
    exact ⟨-i,by rw [rimFace,neg_neg]; exact t.symm⟩
  · intro i k
    obtain ⟨e,h⟩ := (dual D sm).surjective (atPetal D sm d five i k)
    refine ⟨e,?_,read_turn D sm d five six h⟩
    exact (congrArg (fun r : (graph D sm).Dart => r.fst) h).trans
      (WheelNeighborhood.around_fst _ _ _)
  intro i e h
  obtain ⟨a,t,h⟩ := FacialStarCompletion.covers (rotation D sm) (cyclic D sm)
    (base D sm d five i) (dual D sm e) h
  have eq : (graph D sm).degree (base D sm d five i).fst = 6 := six (-i)
  rw [eq] at t
  exact ⟨⟨a,t⟩,read_turn D sm d five six h.symm⟩

theorem opening : ∃ c : Fin 10 → G.Dart,
    Frame D (zone D (petals d.fst (rimFace D sm d))) c d.fst (rimFace D sm d) ∧
      left D ∘ c = boundary D sm d five six :=
  (rosette D sm d five six).frame sm.toBridgelessSphericalCubicMapData
    (geometry_of_minimal D sm) (simple D sm)

end
end FourColor.Augment.Local.Port.Dual.Crown.Native
