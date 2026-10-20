import MettapediaFourColor.SphericalSixStarSupply
import MettapediaFourColor.ReferenceWheelReading

/-!
# Geometric supply consumes the actual reference wheel reduction

The vertices counted here are the actual quotient faces of the native
cubic map. A dart equivalence identifies their graph degree with facial
length. Euler curvature and the shared defect budget supply an all-six
star above seventy-two such vertices. Its genuine oriented occurrence
consumes the empty-pair wheel reduction and the reference's own minimality.
The smaller map need not remain in the degree-five/six subclass.
-/

namespace FourColor.ReferenceSixStarSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24MinimalFaceIntersections
open ReferenceEvenWheelExclusion

noncomputable section
attribute [local instance] Classical.propDecidable
local instance (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {D : Type} [Fintype D] [DecidableEq D]
  (G : Hypermap D) (minimal : G.MinimalCounterExample) (point : D)

/-- Degree counts all incident native edges, with the same facial orbit
used by the sphere's Euler identity. -/
theorem degree_eq_face_darts (f : OrbitFace (original G minimal point).toRotationSystem) :
    (dualGraph G minimal point).degree f =
      (orbitFaceDarts (original G minimal point).toRotationSystem f).card := by
  classical
  let R := (original G minimal point).toRotationSystem
  let e := ActualDualRotation.darts R (native G minimal point).facesTwoSided
    (pairwiseUniqueSharedInteriorEdges (original G minimal point) (native G minimal point))
  let fiber : Finset (dualGraph G minimal point).Dart :=
    Finset.univ.filter fun d => d.fst = f
  have same : (orbitFaceDarts R f).card = fiber.card := by
    apply Finset.card_equiv e
    intro d
    simp only [mem_orbitFaceDarts_iff, fiber, Finset.mem_filter, Finset.mem_univ,
      true_and, e, ActualDualRotation.darts_fst]
  have count : fiber.card = (dualGraph G minimal point).degree f := by
    have eq := (dualGraph G minimal point).dart_fst_fiber_card_eq_degree f
    exact eq.trans (SimpleGraph.degree_instance_independent f _ _)
  exact count.symm.trans same.symm

theorem degree_eq_face_boundary (f : OrbitFace (original G minimal point).toRotationSystem) :
    (dualGraph G minimal point).degree f =
      (orbitFaceBoundary (original G minimal point).toRotationSystem f).card :=
  (degree_eq_face_darts G minimal point f).trans
    (orbitFaceBoundarySimple_of_twoSided (original G minimal point).toRotationSystem
      (native G minimal point).facesTwoSided f).symm

theorem curvature :
    (∑ f : OrbitFace (original G minimal point).toRotationSystem,
      (6 - ((dualGraph G minimal point).degree f : ℤ))) = 12 := by
  have existing := orbitFaceTotalCurvature_eq_twelve
    (original G minimal point).toRotationSystem
    (native G minimal point).spherical
    (orbitFaceBoundarySimple_of_twoSided _ (native G minimal point).facesTwoSided)
  calc
    _ = orbitFaceTotalCurvature (original G minimal point).toRotationSystem := by
      apply Finset.sum_congr rfl
      intro f _
      rw [degree_eq_face_boundary]
    _ = 12 := existing

theorem defects_twelve
    (degrees : ∀ f, (dualGraph G minimal point).degree f = 5 ∨
      (dualGraph G minimal point).degree f = 6) :
    (SixStarCounting.defects (dualGraph G minimal point)).card = 12 :=
  SphericalSixStarSupply.defects_twelve_of_curvature _ degrees (curvature G minimal point)

/-- The supplied star determines an actual dart and the complete empty-pair
profile. Reconstruction and strict descent are inherited from the shared
native law, with no new colouring assumption. -/
theorem no_all_six_star : ¬ SixStarCounting.AllSixStar (dualGraph G minimal point) := by
  classical
  rintro ⟨v, six, neighbors⟩
  obtain ⟨w, edge⟩ := (SimpleGraph.degree_pos_iff_exists_adj
    (G := dualGraph G minimal point) (v := v)).mp (by rw [six]; decide)
  let d : (dualGraph G minimal point).Dart := ⟨(v, w), edge⟩
  have profile : ∀ i : EvenWheelBoundaryReading.Index 1,
      (dualGraph G minimal point).degree
        (EvenWheelIndependentHats.petal
          (original G minimal point) (native G minimal point) d i) =
          if i ∈ (∅ : Finset (Fin 6)) ∨ i - 1 ∈ (∅ : Finset (Fin 6)) then 5 else 6 := by
    intro i
    simp only [Finset.notMem_empty, false_or, ite_false]
    exact neighbors _ (EvenWheelBoundaryReading.petal_adjacent
      (MinimalExceptionalEmbedding.rotation
        (original G minimal point) (native G minimal point)) d i)
  exact ReferenceEvenWheelExclusion.exclude G minimal point d six ∅ profile
    (by decide +kernel) (by simp)

/-- A general reference obstruction has enough actual defects to cover
all its dual vertices. No degree-five/six assumption is used here. -/
theorem card_le_defect_budget :
    Fintype.card (OrbitFace (original G minimal point).toRotationSystem) ≤
      ∑ v ∈ SixStarCounting.defects (dualGraph G minimal point),
        ((dualGraph G minimal point).degree v + 1) :=
  SixStarCounting.card_le_defect_budget _ (no_all_six_star G minimal point)

/-- The finite residual is on dual vertices (native quotient faces), not
on original cubic vertices or darts. It is not enumerated or coloured here. -/
theorem at_most_seventy_two
    (degrees : ∀ f, (dualGraph G minimal point).degree f = 5 ∨
      (dualGraph G minimal point).degree f = 6) :
    Fintype.card (OrbitFace (original G minimal point).toRotationSystem) ≤ 72 := by
  by_contra large
  have star := SphericalSixStarSupply.supply_of_twelve (dualGraph G minimal point)
    degrees (defects_twelve G minimal point degrees) (by omega)
  exact no_all_six_star G minimal point star

/-- The standard reference face-arity restriction supplies the native
degree profile on the same actual face labels. -/
theorem native_degrees_of_arities (degrees : ∀ d : D, G.arity d = 5 ∨ G.arity d = 6) :
    ∀ f, (dualGraph G minimal point).degree f = 5 ∨
      (dualGraph G minimal point).degree f = 6 := by
  intro f
  obtain ⟨d, hd⟩ := exists_dartOrbitFace_eq (original G minimal point).toRotationSystem f
  let e := ActualDualRotation.darts (original G minimal point).toRotationSystem
    (native G minimal point).facesTwoSided
    (pairwiseUniqueSharedInteriorEdges (original G minimal point) (native G minimal point)) d
  obtain ⟨x, hx⟩ := (ReferenceWheelReading.darts G minimal point).surjective e
  have label : (ReferenceWheelReading.darts G minimal point x).fst = f := by
    rw [hx]
    exact hd
  have reading := ReferenceWheelReading.degree G minimal point x
  rw [label] at reading
  exact (degrees x).imp (fun h => reading.trans h) (fun h => reading.trans h)

theorem at_most_seventy_two_of_arities
    (degrees : ∀ d : D, G.arity d = 5 ∨ G.arity d = 6) :
    Fintype.card (OrbitFace (original G minimal point).toRotationSystem) ≤ 72 :=
  at_most_seventy_two G minimal point (native_degrees_of_arities G minimal point degrees)

end
end FourColor.ReferenceSixStarSupply
