import MettapediaFourColor.NativeFaceSideRotation

/-!
# A literal binary cycle supplies its exact native face cut

Spherical facial spanning turns the characteristic vector of a native
edge cycle into a face-side potential. The edge carrier is unchanged;
parallel edges remain different coordinates.
-/
namespace FourColor.NativeCycleFaceCut

open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceTwoSided GoertzelV24FaceBoundaryLinearAlgebra
open GoertzelV24RotationCycleSpace GoertzelV24RotationWalkCycleParity
open EulerianSphere
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

omit [Fintype E] in
def vector (cut : Finset E) : E → F2 := ∑ e ∈ cut, Pi.single e 1

omit [Fintype E] in
theorem vector_apply (cut : Finset E) (e : E) :
    vector cut e = if e ∈ cut then 1 else 0 := by
  simp [vector,Finset.sum_apply,Pi.single_apply]

theorem exists_cut (geometry : Geometry R) (cut : Finset E)
    (cycle : vector cut ∈ cycleSpace R) :
    ∃ side : OrbitFace R → Prop, NativeFaceSideRotation.Cut R side cut := by
  have twoSided := NativeParallelFaceCut.two_sided R geometry
  have dual :=
    GoertzelV24NonisolatedFaceDualConnectedness.orbitFaceInteriorDual_connected_of_vertexCovered
      R (vertex_surjective R geometry) geometry.connected geometry.cyclic
  rw [← range_faceBoundaryLinearMap_eq_cycleSpace R twoSided dual
    geometry.connected geometry.euler] at cycle
  obtain ⟨labels,equation⟩ := cycle
  refine ⟨fun f => labels f = 1,?_⟩
  intro x
  have coordinate := congrFun equation (R.edgeOf x)
  rw [orbitFaceBoundaryLinearMap_apply_edgeOf R twoSided,vector_apply] at coordinate
  have binary (left right : F2) (p : Prop) [Decidable p]
      (eq : left + right = if p then 1 else 0) :
      p ↔ (left = 1 ∧ right ≠ 1) ∨ (right = 1 ∧ left ≠ 1) := by
    have values (x : F2) : x = 0 ∨ x = 1 := by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases values left with rfl | rfl <;> rcases values right with rfl | rfl <;>
      by_cases hp : p <;> simp_all
  exact binary _ _ _ coordinate

theorem triangle_cycle (a b c : R.D)
    (ab : R.vertOf (R.alpha a) = R.vertOf b)
    (bc : R.vertOf (R.alpha b) = R.vertOf c)
    (ca : R.vertOf (R.alpha c) = R.vertOf a)
    (differentAB : R.edgeOf a ≠ R.edgeOf b)
    (differentAC : R.edgeOf a ≠ R.edgeOf c)
    (differentBC : R.edgeOf b ≠ R.edgeOf c) :
    vector {R.edgeOf a,R.edgeOf b,R.edgeOf c} ∈ cycleSpace R := by
  rw [cycleSpace,LinearMap.mem_ker]
  simp only [vector,Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,
    Finset.mem_singleton,differentAB,differentAC,differentBC,or_self,not_false_eq_true]
  rw [map_add,map_add,incidenceMatrix_mulVec_single_edge,
    incidenceMatrix_mulVec_single_edge,incidenceMatrix_mulVec_single_edge,ab,bc,ca]
  funext v
  let point (u : V) : F2 := (Pi.single u (1 : F2) : V → F2) v
  change point (R.vertOf a) + point (R.vertOf b) +
    (point (R.vertOf b) + point (R.vertOf c) + (point (R.vertOf c) + point (R.vertOf a))) = 0
  calc
    _ = (point (R.vertOf a) + point (R.vertOf a)) +
      (point (R.vertOf b) + point (R.vertOf b)) +
      (point (R.vertOf c) + point (R.vertOf c)) := by abel
    _ = 0 := by simp only [zmod2_add_self,add_zero]

end
end FourColor.NativeCycleFaceCut
