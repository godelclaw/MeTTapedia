import MettapediaFourColor.NativeRefinementSphere

/-!
# Original vertices retained as actual refined facial orbits

Every original vertex has one well-defined corner in the refinement,
independent of its chosen incident dart. This map is injective and retains
the original degree. The fine degree-five vertices are exactly its images
of original degree-five vertices.
-/

namespace FourColor.NativeTriangularCharts

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence TriangularRefinement TriangularRefinementFaces
open TriangularRefinementCoordinates EulerianSphere

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)
  (root : OrbitFace R → R.D) (root_face : ∀ f, dartOrbitFace R (root f) = f)
  {k : ℕ} [NeZero k]

theorem corners_equal_of_source {q p : OrbitFace R × Fin 3}
    (same : R.vertOf (chart R geometry root root_face q) =
      R.vertOf (chart R geometry root root_face p)) :
    dartOrbitFace (map (k := k) (coarse R geometry root root_face)) (corner q) =
      dartOrbitFace (map (k := k) (coarse R geometry root root_face)) (corner p) := by
  let A := coarse R geometry root root_face
  obtain ⟨n, eq⟩ := ((coarse_same_vertex R geometry root root_face q p).mpr same).exists_nat_pow_eq
  have fine : ((map (k := k) A).phi ^ n) (corner q) = corner p := by
    rw [corner_pow]
    exact congrArg corner eq
  rw [← fine]
  apply Quotient.sound
  exact (Equiv.Perm.SameCycle.refl _ _).pow_right

def sourceDart (v : V) : R.D := Classical.choose (vertex_surjective R geometry v)

@[simp] theorem sourceDart_source (v : V) : R.vertOf (sourceDart R geometry v) = v :=
  Classical.choose_spec (vertex_surjective R geometry v)

def originalVertex (v : V) : OrbitFace (map (k := k) (coarse R geometry root root_face)) :=
  dartOrbitFace (map (k := k) (coarse R geometry root root_face))
    (corner ((chart R geometry root root_face).symm (sourceDart R geometry v)))

theorem originalVertex_at (q : OrbitFace R × Fin 3) :
    originalVertex (k := k) R geometry root root_face
        (R.vertOf (chart R geometry root root_face q)) =
      dartOrbitFace (map (k := k) (coarse R geometry root root_face)) (corner q) := by
  apply corners_equal_of_source
  simp

theorem native_corner_reading (q : OrbitFace R × Fin 3) (v : V) :
    faceReading (labels R geometry root root_face)
        (dartOrbitFace (map (k := k) (coarse R geometry root root_face)) (corner q)) v =
      k * weight (R.vertOf (chart R geometry root root_face q)) v := by
  change localReading (fun i => (labels R geometry root root_face).vertex (q.1,i))
    (TriangularCellSubdivision.boundaryDart q.2 0) v = _
  rw [local_boundary]
  simp [labels]

theorem originalVertex_reading (v w : V) :
    faceReading (labels R geometry root root_face)
        (originalVertex (k := k) R geometry root root_face v) w = k * weight v w := by
  unfold originalVertex
  rw [native_corner_reading]
  simp

theorem originalVertex_injective :
    Function.Injective (originalVertex (k := k) R geometry root root_face) := by
  intro v w same
  by_contra different
  have read := congrArg (fun x => faceReading (labels R geometry root root_face) x v) same
  rw [originalVertex_reading, originalVertex_reading] at read
  have positive := NeZero.pos k
  simp [weight, Ne.symm different] at read
  omega

variable (short : ∀ v, degree R v = 5 ∨ degree R v = 6)

theorem originalVertex_degree (v : V) :
    degree (refinement (k := k) R geometry root root_face short)
      (originalVertex R geometry root root_face v) = degree R v := by
  unfold originalVertex
  rw [refined_corner_degree]
  simp

theorem five_iff_original (v : OrbitFace (map (k := k) (coarse R geometry root root_face))) :
    degree (refinement R geometry root root_face short) v = 5 ↔
      ∃ w, degree R w = 5 ∧ originalVertex R geometry root root_face w = v := by
  constructor
  · intro five
    obtain ⟨d, rfl⟩ := exists_dartOrbitFace_eq _ v
    rw [CubicDualGeometry.degree_dart] at five
    obtain ⟨q, count, eq⟩ :=
      (RefinementCurvatureFiveSix.five_iff_coarse_corner _ d).mp five
    refine ⟨R.vertOf (chart R geometry root root_face q), ?_, ?_⟩
    · rwa [coarse_face_card] at count
    · rw [originalVertex_at, eq]
  · rintro ⟨w, five, rfl⟩
    rw [originalVertex_degree, five]

end
end FourColor.NativeTriangularCharts
