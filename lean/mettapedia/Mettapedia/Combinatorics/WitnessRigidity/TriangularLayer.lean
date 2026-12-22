import Mettapedia.Combinatorics.WitnessRigidity.MinorQuadratic

/-!
# Retain the degree of the diagonal factors of a triangular Jacobian
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Minor
open Finset MvPolynomial
open scoped Classical
open Jet Mass Tensor

variable {n k : ℕ}

variable {Y Z : Type*}

theorem Good.full {f : Point n → Y} {J : Square n (Test n)} (h : Good f J)
    (z : J.det ≠ 0) : Supports f (3^n * rate J.det.totalDegree) := by
  have a : J.det ∈ space J 0 := by
    exact Submodule.subset_span ⟨J,∅,by simp,by simp,fun _ _ _ => rfl,rfl⟩
  simpa only [pay,pow_zero,mul_one] using h 0 _ a z

def diagonal (L : Point k →ₗ[F] Point k)
    (D : Point n →ₗ[F] Point k →ₗ[F] Point k) (H : Product k) :
    Square k (Test (n+k)) :=
  Matrix.of fun i j => entry (LinearMap.toMatrix' L i j)
    (fun u => LinearMap.toMatrix' (D (Pi.single u 1)) i j) (fun v => differential H v i j)

theorem diagonal_expand (L : Point k →ₗ[F] Point k)
    (D : Point n →ₗ[F] Point k →ₗ[F] Point k) (H : Product k) (x : Point n) :
    (expandAt k x).mapMatrix (diagonal L D H) =
      pencil (jacobian (L + D x) H) (fun i => LinearMap.toMatrix' (D (Pi.single i 1))) := by
  have a := congrArg (LinearMap.toMatrix'.toLinearMap.comp D) (expand x)
  rw [map_sum] at a
  simp only [map_smul,LinearMap.comp_apply,LinearEquiv.coe_coe] at a
  rw [jacobian,map_add,← a]
  ext i j
  simp only [diagonal, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    expand_entry, pencil, jac, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem extend {f : Point n → Y} {a : ℚ} (h : Supports f a) (ha : 0 ≤ a)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    (L : Point k →ₗ[F] Point k) (D : Point n →ₗ[F] Point k →ₗ[F] Point k) (H : Product k)
    (z : (diagonal L D H).det ≠ 0)
    (law : ∀ x, Good (Plane.quad (L + D x) H) (jacobian (L + D x) H))
    (l : ∀ x t u, g (join x t) = g (join x u) →
      Plane.quad (L + D x) H t = Plane.quad (L + D x) H u) :
    Supports g (a * 3^k * rate (diagonal L D H).det.totalDegree) := by
  apply weighted h ha g read old z
  intro x d
  apply (law x).refine (l x)
  rw [extracted,RingHom.map_det,diagonal_expand]
  exact coefficient _ _ _

theorem triangular (first : Law n) (second : Law k)
    (A : Point n →ₗ[F] Point n) (B : Product n) (b : ∀ x y, B x y = B y x)
    (L : Point k →ₗ[F] Point k) (D : Point n →ₗ[F] Point k →ₗ[F] Point k)
    (H : Product k) (s : ∀ t u, H t u = H u t)
    (u : (jacobian A B).det ≠ 0) (v : (diagonal L D H).det ≠ 0)
    (g : Point (n+k) → Z) (read : Z → Point n)
    (old : ∀ x t, read (g (join x t)) = Plane.quad A B x)
    (l : ∀ x t t', g (join x t) = g (join x t') →
      Plane.quad (L + D x) H t = Plane.quad (L + D x) H t') :
    Supports g (3^(n+k) * rate ((jacobian A B).det.totalDegree +
      (diagonal L D H).det.totalDegree)) := by
  have e := extend ((first B b A).full u) (mul_nonneg (by positivity) (rate_pos _).le)
    g read old L D H v (fun _ => second H s _) l
  rw [pow_add,rate_add,mul_mul_mul_comm,← mul_assoc]
  exact e

end Mettapedia.Combinatorics.WitnessRigidity.Minor
