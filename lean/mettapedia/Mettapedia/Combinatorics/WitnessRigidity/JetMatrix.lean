import Mettapedia.Combinatorics.WitnessRigidity.JetOrder
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Degree and local vanishing of a determinant

At each point apply constant row and column transformations over
the field. In the new coordinates the last columns vanish, one
for each dimension in the kernel.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Jet
open Finset MvPolynomial
open scoped Classical

variable {n k : ℕ}

abbrev Square (k : ℕ) (R : Type) := Matrix (Fin k) (Fin k) R

theorem det_degree (M : Square k (Test n)) (h : ∀ i j, (M i j).totalDegree ≤ 1) :
    M.det.totalDegree ≤ k := by
  rw [Matrix.det_apply']
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  rw [← map_intCast (C : F →+* Test n)]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ((sum_le_sum
    (g := fun _ => 1) fun i _ => h (σ i) i).trans ?_)
  simp

theorem det_columns (x : Point n) (M : Square k (Test n)) (v : Fin k → ℕ)
    (h : ∀ i j, Vanishes x (M i j) (v j)) : Vanishes x M.det (∑ j, v j) := by
  rw [Matrix.det_apply']
  apply vanish_sum
  intro σ _
  simpa only [zero_add] using (trivial_order x ((↑(Equiv.Perm.sign σ) : ℤ) : Test n)).mul
    (vanish_prod univ (fun j => M (σ j) j) v (fun j => h _ _))

theorem det_normal (x : Point n) (M : Square k (Test n)) (a b : ℕ)
    (e : Fin k ≃ Fin a ⊕ Fin b)
    (h : (eval x).mapMatrix M = (Matrix.fromBlocks 1 0 0 0).submatrix e e) :
    Vanishes x M.det b := by
  let v : Fin a ⊕ Fin b → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  have s : ∑ j, v (e j) = b := by
    rw [e.sum_comp, Fintype.sum_sum_type]
    simp [v]
  rw [← s]
  apply det_columns
  intro i j
  cases l : e j with
  | inl => exact trivial_order _ _
  | inr =>
    apply order_one
    have q := congrArg (fun A => A i j) h
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,l] at q
    cases t : e i <;> simpa [t] using q

theorem cancel_constant (x : Point n) (p : Test n) {a : F} (z : a ≠ 0) (k : ℕ)
    (h : Vanishes x (C a * p) k) : Vanishes x p k := by
  intro d v
  apply h
  rw [map_mul,shift_C,coeff_C_mul]
  exact mul_ne_zero z v

theorem det_order (x : Point n) (M : Square k (Test n)) :
    Vanishes x M.det (k - ((eval x).mapMatrix M).rank) := by
  let A := (eval x).mapMatrix M
  obtain ⟨V,U,e,u,v,t⟩ := A.exists_rank_normal_form
  let φ := (C : F →+* Test n)
  have val (L : Square k F) : (eval x).mapMatrix (φ.mapMatrix L) = L := by
    ext; simp [φ,RingHom.mapMatrix_apply]
  have r := det_normal x (φ.mapMatrix V * M * φ.mapMatrix U) _ _ e (by
    rw [map_mul,map_mul,val,val]; exact t)
  rw [Matrix.det_mul,Matrix.det_mul,← RingHom.map_det,← RingHom.map_det,
    mul_comm _ (φ U.det),Fintype.card_fin] at r
  exact cancel_constant x _ ((Matrix.isUnit_iff_isUnit_det V).mp u).ne_zero _
    (cancel_constant x _ ((Matrix.isUnit_iff_isUnit_det U).mp v).ne_zero _ r)

end Mettapedia.Combinatorics.WitnessRigidity.Jet
