import MettapediaFourColor.NativeDiskCone

/-!
# Exact size and old degrees of the actual disk cone

The cone adds exactly one edge at every boundary vertex. Euler balance
then counts both orientations of those edges. These identities concern
the actual constructed sphere, including every original disk vertex.
-/
namespace FourColor.NativeDiskCone

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open TriangularDiskDouble EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

theorem old_degree (v : V) : (graph R).degree (old R v) =
    (rotationPrimalGraph R).degree v + (if boundary R v then 1 else 0) := by
  let before := (rotationPrimalGraph R).neighborFinset v
  let added : Finset (Vertex R) := if boundary R v then {apex R} else ∅
  have equality : (graph R).neighborFinset (old R v) = before.image (old R) ∪ added := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    constructor
    · intro edge
      rcases exhaustive R w with ⟨u,rfl⟩ | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨u,((rotationPrimalGraph R).mem_neighborFinset v u).mpr
            ((old_adj R v u).mp edge),rfl⟩)
      · have onBoundary := (apex_adj R v).mp edge.symm
        apply Finset.mem_union_right
        simp only [added,ite_eq_left onBoundary,Finset.mem_singleton]
    · intro member
      rcases Finset.mem_union.mp member with before | atApex
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp before
        exact (old_adj R v u).mpr (((rotationPrimalGraph R).mem_neighborFinset v u).mp hu)
      · by_cases onBoundary : boundary R v
        · have same : w = apex R := by
            simpa only [added,ite_eq_left onBoundary,Finset.mem_singleton] using atApex
          rw [same]
          exact ((apex_adj R v).mpr onBoundary).symm
        · simp only [added,ite_eq_right onBoundary,Finset.notMem_empty] at atApex
  have separate : Disjoint (before.image (old R)) added := by
    apply Finset.disjoint_left.mpr
    intro w hw ha
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hw
    by_cases onBoundary : boundary R v
    · have same : old R u = apex R := by
        simpa only [added,ite_eq_left onBoundary,Finset.mem_singleton] using ha
      exact old_ne_apex R u same
    · simp only [added,ite_eq_right onBoundary,Finset.notMem_empty] at ha
  rw [← SimpleGraph.card_neighborFinset_eq_degree,equality,
    Finset.card_union_of_disjoint separate,Finset.card_image_of_injective _ (old_injective R)]
  by_cases onBoundary : boundary R v <;> simp [added,before,onBoundary]

variable (disk : DiskGeometry R) (simple : NativeSimpleCore.Simple R)

include disk simple in
theorem darts (large : 3 ≤ Fintype.card V) :
    Fintype.card (graph R).Dart =
      Fintype.card R.D + 2 * (orbitFaceDarts R (outer R)).card := by
  let S := (data R disk simple large).toRotationSystem
  have output := EulerianSphere.ofSimple (data R disk simple large)
    (sphere R disk simple large)
  have outputDarts := EulerianSphere.dart_count S output
  have outputEdges := S.card_darts_eq_twice_card_edges
  have outputEuler := output.euler
  have outputVertices := carrier_count R
  have inputFaces := original_face_balance R disk.triangles
  have inputEdges := R.card_darts_eq_twice_card_edges
  have inputEuler := disk.euler
  change Fintype.card (graph R).Dart =
    3 * Fintype.card (OrbitFace S) at outputDarts
  change Fintype.card (graph R).Dart =
    2 * Fintype.card (graph R).edgeSet at outputEdges
  change (Fintype.card (Vertex R) : ℤ) - Fintype.card (graph R).edgeSet +
    Fintype.card (OrbitFace S) = 2 at outputEuler
  omega

end
end FourColor.NativeDiskCone
