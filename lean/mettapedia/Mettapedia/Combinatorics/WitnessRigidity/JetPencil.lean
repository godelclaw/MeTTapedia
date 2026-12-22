import Mettapedia.Combinatorics.WitnessRigidity.JetJoin
import Mettapedia.Combinatorics.WitnessRigidity.TopPowers

/-!
# The normalized pencil in coordinates
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Jet
open Finset MvPolynomial
open scoped Classical

variable {n k : ℕ} {Y Z : Type*}

theorem expand (x : Point n) : ∑ i, x i • (Pi.single i (1 : F) : Point n) = x := by
  ext j
  simp [Finset.sum_apply,Pi.single_apply, smul_eq_mul]

theorem pencil (D : Point n →ₗ[F] Point k →ₗ[F] Point k) :
    ∃ M : Square k (Test n), M.det ≠ 0 ∧ (∀ i j, (M i j).totalDegree ≤ 1) ∧
      ∀ (x : Point n) (t : Point k), ((eval x).mapMatrix M).mulVec t = t + D x t := by
  let L := LinearMap.toMatrix'.toLinearMap.comp D
  choose p d a using fun i j : Fin k => Top.affine ((1 : Square k F) i j)
    (fun l : Fin n => L (Pi.single l 1) i j)
  let M := Matrix.of p
  have e (x : Point n) : (eval x).mapMatrix M = 1 + L x := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply]
    change eval x (p i j) = _
    rw [a]
    have ex := congrArg (fun u => L u i j) (expand x)
    simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at ex
    rw [ex]
  have z : M.det ≠ 0 := by
    intro h
    have q := (eval (0 : Point n)).map_det M
    rw [h,map_zero,e,map_zero,add_zero,Matrix.det_one] at q
    exact zero_ne_one q
  refine ⟨M,z,d,fun x t => ?_⟩
  rw [e,Matrix.add_mulVec,Matrix.one_mulVec]
  exact congrArg (t + ·) (LinearMap.toMatrix'_mulVec (D x) t)

theorem Wide.normal {f : Point n → Y} (h : Wide f)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ (x : Point n) (t : Point k), read (g (join x t)) = f x)
    (D : Point n →ₗ[F] Point k →ₗ[F] Point k)
    (e : ∀ (x : Point n) (t v : Point k), g (join x t) = g (join x v) →
       t + D x t = v + D x v) : Wide g := by
  obtain ⟨M,z,b,r⟩ := Jet.pencil D
  apply h.pencil g read old M z b
  intro x t v a
  rw [r,r]
  exact e x t v a

end Mettapedia.Combinatorics.WitnessRigidity.Jet
