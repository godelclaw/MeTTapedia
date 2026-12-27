import Mettapedia.Combinatorics.WitnessRigidity.TestTensorBlocks

/-!
# Tests with indeterminate weights work over the original field
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TestTensor
open Matrix Finset EdgeRank Equiv
open scoped Classical

variable {K V Y T W X : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype Y] [DecidableEq Y] [Fintype T] [Fintype W] [Fintype X]
open scoped Kronecker
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

open MvPolynomial
variable {F : Type*} [Field F] [Algebra K F]

/-- Apply an arbitrary K-linear functional to each coefficient. -/
noncomputable def project {I : Type*} (f : F →ₗ[K] K) (P : MvPolynomial I F) : MvPolynomial I K :=
  ∑ d ∈ P.support, monomial d (f (coeff d P))

theorem project_eval {I : Type*} (f : F →ₗ[K] K) (P : MvPolynomial I F) (a : I → K) :
    eval a (project f P) = f (eval (algebraMap K F ∘ a) P) := by
  rw [project,map_sum,eval_eq (algebraMap K F ∘ a),map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [eval_monomial,mul_comm (coeff d P),mul_comm (f (coeff d P))]
  rw [← smul_eq_mul,← f.map_smul,Algebra.smul_def]
  simp [Finsupp.prod]

omit [DecidableEq V] in
theorem extend_expansion {y : Perm V → K} {u : T → V → V → K} {c : T → K}
    (h : Expansion y u c) :
    Expansion (algebraMap K F ∘ y) (fun i j => algebraMap K F ∘ u i j) (algebraMap K F ∘ c) := by
  intro p
  simp [h p,product]

omit [DecidableEq V] in
theorem extend_border {y : Perm V → K} (h : Border T y) :
    Border T (algebraMap K F ∘ y) := by
  intro P van
  let b := Module.Free.chooseBasis K F
  apply b.ext_elem
  intro i
  change b.coord i _ = b.coord i 0
  rw [map_zero,← project_eval]
  apply h
  intro z u c exp
  rw [project_eval,van _ _ _ (extend_expansion exp),map_zero]

theorem extend_sign (h : Border T (signValue K (Y := V))) :
    Border T (signValue F (Y := V)) := by
  have eq : signValue F (Y := V) = algebraMap K F ∘ signValue K := by
    funext p
    simp [signValue]
  rw [eq]
  exact extend_border h

theorem extended {n a b : ℕ} (test : Has F n a b)
    (p : Border T (signValue K (Y := Fin n))) : a ≤ Fintype.card T * b :=
  test.lower (extend_sign p)

end Mettapedia.Combinatorics.WitnessRigidity.TestTensor
