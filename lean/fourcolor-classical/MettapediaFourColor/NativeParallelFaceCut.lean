import MettapediaFourColor.TriangularFaceVertices
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationWalkCycleParity
import Mettapedia.GraphTheory.FourColor.GoertzelV24NonisolatedFaceDualConnectedness

/-!
# Two literal parallel edges separate a native triangular sphere

The two edge columns remain distinct even though their endpoint pairs agree.
Their binary incidence boundary vanishes. Spherical facial spanning therefore
supplies an exact two-edge face cut, without identifying parallel edges.
-/
namespace FourColor.NativeParallelFaceCut

open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceTwoSided GoertzelV24FaceBoundaryLinearAlgebra
open GoertzelV24RotationCycleSpace GoertzelV24RotationWalkCycleParity
open EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)

include geometry

theorem two_sided : OrbitFacesTwoSided R := by
  intro d same
  have equal : R.phi d = R.alpha d :=
    TriangularFaceVertices.source_injective R geometry
      (by simpa only [dartOrbitFace_phi_eq] using same) (R.vert_rho _)
  apply TriangularFaceVertices.source_two_ne R geometry d
  rw [equal]
  change R.vertOf (R.rho (R.alpha (R.alpha d))) = R.vertOf d
  rw [R.alpha_involutive,R.vert_rho]

theorem exists_cut (a b : R.D)
    (source : R.vertOf a = R.vertOf b)
    (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
    (different : R.edgeOf a ≠ R.edgeOf b) :
    ∃ side : OrbitFace R → Prop, ∀ x : R.D,
      R.edgeOf x ∈ ({R.edgeOf a,R.edgeOf b} : Finset E) ↔
        (side (dartOrbitFace R x) ∧ ¬ side (dartOrbitFace R (R.alpha x))) ∨
        (side (dartOrbitFace R (R.alpha x)) ∧ ¬ side (dartOrbitFace R x)) := by
  let vector : E → F2 := Pi.single (R.edgeOf a) 1 + Pi.single (R.edgeOf b) 1
  have cycle : vector ∈ cycleSpace R := by
    rw [cycleSpace,LinearMap.mem_ker]
    dsimp only [vector]
    rw [map_add,incidenceMatrix_mulVec_single_edge,incidenceMatrix_mulVec_single_edge,
      ← source,← target]
    funext v
    exact zmod2_add_self _
  have dual :=
    GoertzelV24NonisolatedFaceDualConnectedness.orbitFaceInteriorDual_connected_of_vertexCovered
      R (vertex_surjective R geometry) geometry.connected geometry.cyclic
  rw [← range_faceBoundaryLinearMap_eq_cycleSpace R (two_sided R geometry) dual
    geometry.connected geometry.euler] at cycle
  obtain ⟨labels,equation⟩ := cycle
  refine ⟨fun f => labels f = 1,?_⟩
  intro x
  have coordinate := congrFun equation (R.edgeOf x)
  rw [orbitFaceBoundaryLinearMap_apply_edgeOf R (two_sided R geometry)] at coordinate
  have value : vector (R.edgeOf x) =
      if R.edgeOf x ∈ ({R.edgeOf a,R.edgeOf b} : Finset E) then 1 else 0 := by
    by_cases first : R.edgeOf x = R.edgeOf a
    · simp [vector,first,different]
    · by_cases second : R.edgeOf x = R.edgeOf b
      · simp [vector,second,different.symm]
      · simp [vector,first,second]
  rw [value] at coordinate
  have binary (left right : F2) (p : Prop) [Decidable p]
      (eq : left + right = if p then 1 else 0) :
      p ↔ (left = 1 ∧ right ≠ 1) ∨ (right = 1 ∧ left ≠ 1) := by
    have named : left ≠ right ↔
        (left = 1 ∧ right ≠ 1) ∨ (right = 1 ∧ left ≠ 1) := by
      have values (x : F2) : x = 0 ∨ x = 1 := by
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases values left with rfl | rfl <;> rcases values right with rfl | rfl <;> simp
    have supported : p ↔ left + right = 1 := by
      rw [eq]
      by_cases hp : p <;> simp [hp]
    exact supported.trans ((f2_add_eq_one_iff_ne left right).trans named)
  exact binary _ _ _ coordinate

end
end FourColor.NativeParallelFaceCut
