import MettapediaFourColor.NativeRefinementOldVertices
import MettapediaFourColor.RefinementInteriorStars

/-! # Distinct refined neighbours at original vertices

The barycentric reading of a corner neighbour records its original source
with weight `k - 1` and its original target with weight one. Thus native
simplicity survives at every old vertex, at every positive frequency.
-/
namespace FourColor.NativeTriangularCharts
open Mettapedia.GraphTheory.FourColor EulerianSphere
open TriangularRefinement TriangularRefinementFaces TriangularRefinementCoordinates
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)
  (root : OrbitFace R → R.D) (root_face : ∀ f, dartOrbitFace R (root f) = f)
  (short : ∀ v, degree R v = 5 ∨ degree R v = 6)
  {k : ℕ} [NeZero k]

theorem corner_target_reading (q : OrbitFace R × Fin 3) (v : V) :
    faceReading (labels R geometry root root_face)
      (dartOrbitFace (map (k := k) (coarse R geometry root root_face))
        ((map (coarse R geometry root root_face)).alpha (corner q))) v =
      (k - 1) * weight (R.vertOf (chart R geometry root root_face q)) v +
        weight (R.vertOf (R.alpha (chart R geometry root root_face q))) v := by
  rw [dartOrbitFace_alpha_eq_dartOrbitFace_rho]
  change localReading (fun i => (labels R geometry root root_face).vertex (q.1, i))
    (turn (TriangularCellSubdivision.boundaryDart q.2 0)) v = _
  rw [local_boundary_turn]
  simp only [Fin.val_zero, zero_add, one_mul]
  change (k - 1) * weight (R.vertOf (side R root q.1 q.2)) v +
    weight (R.vertOf (side R root q.1 (q.2 + 1))) v =
    (k - 1) * weight (R.vertOf (side R root q.1 q.2)) v +
    weight (R.vertOf (R.alpha (side R root q.1 q.2))) v
  rw [← side_target R geometry root root_face q.1 q.2]

theorem corner_simple (simple : ∀ v, TriangularFlip.SimpleAt R v)
    (q : OrbitFace R × Fin 3) :
    TriangularFlip.SimpleAt (refinement (k := k) R geometry root root_face short)
      (dartOrbitFace (map (coarse R geometry root root_face)) (corner q)) := by
  let A := coarse R geometry root root_face
  let M := map (k := k) A
  have represent (x : M.D) (same : dartOrbitFace M x = dartOrbitFace M (corner q)) :
      ∃ p, corner p = x := by
    have cycle : M.phi.SameCycle (corner q) x := Quotient.exact same.symm
    obtain ⟨n, eq⟩ := cycle.exists_nat_pow_eq
    refine ⟨(coarsePhi A ^ n) q, ?_⟩
    rw [← corner_pow]
    exact eq
  intro x y hx hy targets
  obtain ⟨p, rfl⟩ := represent x hx
  obtain ⟨r, rfl⟩ := represent y hy
  have source : R.vertOf (chart R geometry root root_face p) =
      R.vertOf (chart R geometry root root_face r) := by
    apply originalVertex_injective (k := k) R geometry root root_face
    rw [originalVertex_at, originalVertex_at]
    exact hx.trans hy.symm
  have target : R.vertOf (R.alpha (chart R geometry root root_face p)) =
      R.vertOf (R.alpha (chart R geometry root root_face r)) := by
    have read (v : V) := congrArg
      (fun z => faceReading (labels R geometry root root_face) z v) targets
    change ∀ v, faceReading (labels R geometry root root_face)
      (dartOrbitFace M (M.alpha (corner p))) v =
      faceReading (labels R geometry root root_face)
      (dartOrbitFace M (M.alpha (corner r))) v at read
    have weights (v : V) :
        weight (R.vertOf (R.alpha (chart R geometry root root_face p))) v =
          weight (R.vertOf (R.alpha (chart R geometry root root_face r))) v := by
      have eq := read v
      rw [corner_target_reading, corner_target_reading, source] at eq
      exact Nat.add_left_cancel eq
    by_contra different
    have eq := weights (R.vertOf (R.alpha (chart R geometry root root_face p)))
    have reverse : R.vertOf (R.alpha (chart R geometry root root_face r)) =
        R.vertOf (R.alpha (chart R geometry root root_face p)) := by
      simpa [weight] using eq
    exact different reverse.symm
  have darts := simple _ _ _ rfl source.symm target
  exact congrArg corner ((chart R geometry root root_face).injective darts)

end
end FourColor.NativeTriangularCharts
