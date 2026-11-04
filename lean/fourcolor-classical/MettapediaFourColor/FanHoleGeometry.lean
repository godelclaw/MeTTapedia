import MettapediaFourColor.FanHoleCycles
import MettapediaFourColor.FanHoleConnectivity

/-!
# Spherical geometry and exact degree balance of fan filling

A filling removes one vertex, three edges and two triangular faces.
Every count uses actual retained carriers; connectedness and faithful
vertex rotations are proved before applying Euler's identity.
-/

namespace FourColor.FanHoleStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open EulerianSphere EulerianDartGeometry
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : ℕ} [NeZero n]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6)
  (boundary : Function.Injective (neighbour (n := n) R d))

include geometry arity allowed boundary

theorem filled_degree (v : FillVertex R d) :
    degree (filled R d geometry arity allowed boundary) v =
      (Finset.univ.filter fun x : R.D => keep (n := n) R d x ∧ label (n := n) R d (R.vertOf x) = v.val).card := by
  unfold degree RotationSystem.dartsAt
  apply Finset.card_bij (fun x _ => x.val)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property,
      congrArg Subtype.val (Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ same
    exact Subtype.ext same
  · intro x hx
    obtain ⟨_,hk,hv⟩ := Finset.mem_filter.mp hx
    exact ⟨⟨x,hk⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.ext hv⟩,rfl⟩

theorem filled_degree_balance (v : FillVertex R d) :
    degree (filled R d geometry arity allowed boundary) v +
      ((removed (n := n) R d).filter fun x => label (n := n) R d (R.vertOf x) = v.val).card =
      (Finset.univ.filter fun x : R.D => label (n := n) R d (R.vertOf x) = v.val).card := by
  rw [filled_degree]
  let fibre := Finset.univ.filter fun x : R.D => label (n := n) R d (R.vertOf x) = v.val
  have balance := Finset.card_filter_add_card_filter_not (s := fibre) (keep (n := n) R d)
  have kept : fibre.filter (keep (n := n) R d) =
      Finset.univ.filter (fun x : R.D => keep (n := n) R d x ∧ label (n := n) R d (R.vertOf x) = v.val) := by
    ext x
    simp [fibre,and_comm]
  have erased : fibre.filter (fun x => ¬ keep (n := n) R d x) =
      (removed (n := n) R d).filter (fun x => label (n := n) R d (R.vertOf x) = v.val) := by
    ext x
    simp [fibre,keep,and_comm]
  rw [kept,erased] at balance
  exact balance

theorem triangles_filled :
    ∀ f : OrbitFace (filled R d geometry arity allowed boundary),
      (orbitFaceDarts (filled R d geometry arity allowed boundary) f).card = 3 :=
  triangles_of_cube _ (filled_face_cube R d geometry arity allowed boundary)

/-- The actual filled rotation is again a connected spherical triangulation. -/
theorem sphere_filled :
    Geometry (filled R d geometry arity allowed boundary) := by
  let S := filled R d geometry arity allowed boundary
  have vertices := filled_vertex_count R d
  have darts := filled_dart_count R d geometry arity allowed boundary
  have old := EulerianSphere.curvature R geometry
  have degrees : (∑ v : V, (degree R v : ℤ)) = Fintype.card R.D := by
    exact_mod_cast sum_degrees R
  rw [Finset.sum_sub_distrib,degrees] at old
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at old
  have faces : Fintype.card S.D = 3 * Fintype.card (OrbitFace S) := by
    calc
      _ = ∑ f : OrbitFace S, (orbitFaceDarts S f).card :=
        (sum_card_orbitFaceDarts_eq_card_darts S).symm
      _ = ∑ _f : OrbitFace S, 3 :=
        Finset.sum_congr rfl (fun f _ => triangles_filled R d geometry arity allowed boundary f)
      _ = _ := by simp [Nat.mul_comm]
  have edges := S.card_darts_eq_twice_card_edges
  refine ⟨connected_filled R d geometry arity allowed boundary,
    cyclic_filled R d geometry arity allowed boundary,?_,triangles_filled R d geometry arity allowed boundary⟩
  dsimp [S] at faces edges
  omega

end
end FourColor.FanHoleStar
