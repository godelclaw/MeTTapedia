import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesEvaluate

/-!
# Encoding disjointness by evaluations of a polynomial with prescribed roots
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open Polynomial

def root (F : I → ℝ) (B : Finset I) : ℝ[X] :=
  ∏ i ∈ B, (Polynomial.X - Polynomial.C (F i))

def coordinate (F : I → ℝ) (b : ℕ) (j : Fin (b+1)) (B : Finset I) :=
  (root F B).coeff j.val

theorem degree_bound (F : I → ℝ) (B : Finset I) : (root F B).natDegree ≤ B.card := by
  apply (natDegree_prod_le ..).trans
  simp

theorem evaluation (F : I → ℝ) (hb : B.card ≤ b) (x : ℝ) :
    observe (coordinate F b) x B = ∏ y ∈ B, (x-F y) := by
  have he : (root F B).natDegree < b+1 := Nat.lt_succ_iff.mpr ((degree_bound F B).trans hb)
  calc
    _ = (root F B).eval x := by
      rw [eval_eq_sum_range' he,← Fin.sum_univ_eq_sum_range]
      simp only [observe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coordinate,mul_comm]
    _ = _ := by simp [root,eval_prod]

theorem constant_ne (F : I → ℝ) (b : ℕ) (h : ∀ i ∈ B, F i ≠ 0) :
    coordinate F b 0 B ≠ 0 := by
  change (root F B).coeff 0 ≠ 0
  rw [coeff_zero_eq_eval_zero,root,eval_prod]
  exact prod_ne_zero_iff.mpr fun i hi => by simp [h _ hi]

theorem detects (hf : ∀ i ∈ U, ∀ j, F i = F j → i = j) (hp : ∀ i, F i ≠ 0)
    (ha : A ⊆ U) (hb : B.card ≤ b) (a : ℕ) :
    joint (coordinate F b) F a A B ≠ 0 ↔ Disjoint A B := by
  rw [occurs _ _ _ _ _ (constant_ne _ _ (fun i _ => hp i))]
  simp_rw [evaluation _ hb,prod_ne_zero_iff,sub_ne_zero]
  constructor
  · exact fun h => disjoint_left.mpr fun i hi hi' => h i hi i hi' rfl
  intro hd i hi j hj he
  exact disjoint_left.mp hd hi (hf i (ha hi) j he ▸ hj)

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
