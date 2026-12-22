import Mettapedia.Combinatorics.WitnessRigidity.MinorMatrix
import Mettapedia.Combinatorics.WitnessRigidity.MassObstruction

/-!
# A local condition on the Jacobian of each quadratic reading
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Minor
open Finset MvPolynomial
open scoped Classical
open Jet Mass Tensor

variable {n k : ℕ}

abbrev Product (k : ℕ) := Point k →ₗ[F] Point k →ₗ[F] Point k

def differential (H : Product k) (i : Fin k) : Square k F :=
  LinearMap.toMatrix' (H (Pi.single i 1) + H.flip (Pi.single i 1))

def jacobian (L : Point k →ₗ[F] Point k) (H : Product k) :=
  jac (LinearMap.toMatrix' L) (differential H)

theorem represents (L : Point k →ₗ[F] Point k) (H : Product k) (x v : Point k) :
    ((eval x).mapMatrix (jacobian L H)).mulVec v = L v + (H x v + H v x) := by
  have t : (eval x).mapMatrix (jacobian L H) = LinearMap.toMatrix' (L + (H x + H.flip x)) := by
    have e : ∑ i, x i • differential H i = LinearMap.toMatrix' (H x + H.flip x) := by
      let g := LinearMap.toMatrix'.toLinearMap.comp (H+H.flip)
      have a := congrArg g (expand x)
      rw [map_sum] at a
      simp only [map_smul] at a
      exact a
    rw [map_add,← e]
    ext i j
    simp only [jacobian,jac, RingHom.mapMatrix_apply,Matrix.map_apply,
      Matrix.of_apply,map_add,map_sum,map_mul,eval_C,eval_X,Matrix.add_apply,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [t,LinearMap.toMatrix'_mulVec]
  rfl

def Law (k : ℕ) : Prop :=
  ∀ (H : Product k), (∀ x y, H x y = H y x) →
    ∀ L : Point k →ₗ[F] Point k, Good (Plane.quad L H) (jacobian L H)

theorem linear_family (D : Point n →ₗ[F] Point k →ₗ[F] Point k) (x : Point n) :
    LinearMap.toMatrix' (LinearMap.id + D x) =
      1 + ∑ i, x i • LinearMap.toMatrix' (D (Pi.single i 1)) := by
  have a := congrArg (LinearMap.toMatrix'.toLinearMap.comp D) (expand x)
  rw [map_sum] at a
  simp only [map_smul] at a
  rw [map_add,LinearMap.toMatrix'_id]
  exact congrArg (1 + ·) a.symm

theorem layer {Y Z : Type*} {f : Point n → Y} (h : Shared f)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    (D : Point n →ₗ[F] Point k →ₗ[F] Point k) (H : Product k)
    (law : ∀ x, Good (Plane.quad (LinearMap.id + D x) H)
      (jacobian (LinearMap.id + D x) H))
    (l : ∀ x t u, g (join x t) = g (join x u) →
      Plane.quad (LinearMap.id + D x) H t = Plane.quad (LinearMap.id + D x) H u) :
    Shared g := by
  let A := fun i => LinearMap.toMatrix' (D (Pi.single i 1))
  let B := differential H
  apply assemble h g read old (form A B) (active _ _) (fun _ _ => low_entry _ _ _)
    (fun x => jacobian (LinearMap.id + D x) H) A
  · intro x
    rw [jacobian,linear_family]
    exact form_expand _ _ _
  exact fun x => (law x).refine (l x)

end Mettapedia.Combinatorics.WitnessRigidity.Minor
