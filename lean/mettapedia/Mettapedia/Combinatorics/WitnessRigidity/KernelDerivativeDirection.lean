import Mettapedia.Combinatorics.WitnessRigidity.ReachableRowsBinary
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# When the derivative of a matrix has rank one modulo the original rows

A separating polynomial kernel vector suffices. Differentiating it
gives a witness that is still annihilated by every constant row.
The argument works even in characteristic two.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.KernelDerivative
open Finset Matrix MvPolynomial PrimitiveRows WideMinors LaminarMinors ReachableRows
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] [Fintype J] {A : Table r J (Poly σ K)}

abbrev Diff (σ K : Type*) [Field K] := Derivation K (Poly σ K) (Poly σ K)

omit [Fintype J] in
theorem scalar (d : Diff σ K) (k : K) : d (C k) = 0 :=
  d.map_algebraMap k

theorem leibniz (d : Diff σ K) (x y : J → Poly σ K) :
    d (x ⬝ᵥ y) = x ⬝ᵥ (d ∘ y) + (d ∘ x) ⬝ᵥ y := by
  simp only [dotProduct,map_sum,Derivation.leibniz,smul_eq_mul,Function.comp_apply,
    Finset.sum_add_distrib,mul_comm (y _) (d _)]

theorem blind (d : Diff σ K) {y : J → Poly σ K} (h : TightWeights.Blind A y) :
    TightWeights.Blind A (d ∘ y) := by
  intro v hv
  have eq := leibniz d (C ∘ v) y
  rw [h v hv,map_zero,show d ∘ C ∘ v = (0 : J → Poly σ K) from
    funext (fun k => scalar d (v k)),zero_dotProduct,add_zero] at eq
  exact eq.symm

theorem residual (d : Diff σ K) (B : Table r J (Poly σ K))
    (invisible : ∀ y, (∀ i, A i ⬝ᵥ y = 0) → ∀ i, B i ⬝ᵥ y = 0)
    (u : Fin r → K) (v : J → K)
    (change : ∀ i, d ∘ A i = B i + (C (u i) : Poly σ K) • (C ∘ v : J → Poly σ K)) :
    u ∈ outputs A ∨ v ∈ constants A := by
  apply or_iff_not_imp_right.mpr
  intro out
  obtain ⟨y,h,zero,live⟩ := witness out
  refine ⟨-((C ∘ v) ⬝ᵥ y),d ∘ y,neg_ne_zero.mpr live,blind d h,fun i => ?_⟩
  have eq := leibniz d (A i) y
  rw [zero,map_zero,change i,add_dotProduct,invisible y zero,zero_add,
    smul_dotProduct,smul_eq_mul] at eq
  rw [neg_mul,mul_comm]
  exact eq_neg_of_add_eq_zero_left eq.symm

theorem alternative (d : Diff σ K) (b : Fin r → Poly σ K)
    (u : Fin r → K) (v : J → K)
    (change : ∀ i, d ∘ A i = b i • A i + (C (u i) : Poly σ K) • (C ∘ v : J → Poly σ K)) :
    u ∈ outputs A ∨ v ∈ constants A := by
  refine residual d (A := A) (Matrix.of fun i => b i • A i) ?_ u v change
  intro y zero i
  change (b i • A i) ⬝ᵥ y = 0
  rw [smul_dotProduct,zero,smul_zero]

theorem modulo_rows (d : Diff σ K) (big : Large A) {B : Table r J (Poly σ K)}
    (sub : Within B A) (u : Fin r → K) (v : J → K)
    (change : ∀ i, d ∘ A i = B i + (C (u i) : Poly σ K) • (C ∘ v : J → Poly σ K)) :
    u ∈ outputs A ∨ v ∈ constants A :=
  residual d B (fun _ zero i => ReachableRows.column big (sub i) zero) u v change

end Mettapedia.Combinatorics.WitnessRigidity.KernelDerivative
