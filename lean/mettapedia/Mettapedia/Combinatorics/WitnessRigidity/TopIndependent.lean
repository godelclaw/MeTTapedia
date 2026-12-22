import Mettapedia.Combinatorics.WitnessRigidity.TopDual
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Set.Card

/-!
# Counting values by independent output tests

A test is an arbitrary scalar function of a readout. Distinct leading
monomials within the finite grid certify independence after pullback.
No degree condition is needed on the tests themselves.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Top
open Finset MvPolynomial
variable {K I : Type*} [Field K] [Fintype I]

variable {X J Y : Type*} [Fintype K] [Fintype J]

theorem independent {f : J → (I → K) → K} {a : J → I → ℕ}
    (h : ∀ j, Lead (f j) (a j)) (ok : ∀ j, fits K (a j)) (inj : Function.Injective a) :
    LinearIndependent K f := by
  classical
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c e i
  by_contra n
  let S := univ.filter (fun j => c j ≠ 0)
  obtain ⟨j,m,t⟩ := S.exists_max_image (fun k => weight (a k))
    ⟨i,mem_filter.mpr ⟨mem_univ _,n⟩⟩
  have zero : ∑ k, c k * ∑ x, probe (a j) x * f k x = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    simp_rw [mul_left_comm _ (probe (a j) x),← mul_sum]
    have u := congrFun e x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at u
    rw [u,mul_zero]
  rw [sum_eq_single j] at zero
  · rw [dual (h j) le_rfl (ok j)] at zero
    exact (mem_filter.mp m).2 ((mul_eq_zero.mp zero).resolve_right (by simp))
  · intro k _ ne
    by_cases v : c k = 0
    · simp [v]
    rw [dual (h k) (t k (mem_filter.mpr ⟨mem_univ _,v⟩)) (ok j)]
    simp [inj.ne ne]
  · simp

omit [Fintype K] in
theorem count [Finite X] (P : X → Y) (g : J → Y → K)
    (li : LinearIndependent K (fun j => g j ∘ P)) :
    Fintype.card J ≤ (Set.range P).ncard := by
  classical
  let u (j : J) (y : Set.range P) := g j y.val
  have b : LinearIndependent K u := by
    refine Fintype.linearIndependent_iff.mpr fun c e => ?_
    apply Fintype.linearIndependent_iff.mp li
    funext x
    simpa [u,Finset.sum_apply] using congrFun e (Set.rangeFactorization P x)
  let _ := Fintype.ofFinite (Set.range P)
  simpa only [Set.ncard_eq_toFinset_card',Set.toFinset_card,Module.finrank_pi]
    using b.fintype_card_le_finrank

theorem image (P : (I → K) → Y) (g : J → Y → K) {a : J → I → ℕ}
    (h : ∀ j, Lead (g j ∘ P) (a j)) (ok : ∀ j, fits K (a j)) (inj : Function.Injective a) :
    Fintype.card J ≤ (Set.range P).ncard :=
  count P g (independent h ok inj)

end Mettapedia.Combinatorics.WitnessRigidity.Top
