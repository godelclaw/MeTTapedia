import Mettapedia.Combinatorics.WitnessRigidity.LiftKernel
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Counting shared vertical directions

Rows in C have a scalar off-diagonal interaction and share a shift
column. All other columns can be detected separately after the first
group has been eliminated.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {I Y Z : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

structure Charge (T : Tests I Y) (Z : Type*) [AddCommGroup Z] [Module F Z] where
  C : Finset I
  z : I → Z
  shift : Z
  row : I → Z →ₗ[F] Y
  self : ∀ i ∈ C, row i (z i) = -T.diag i
  off : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → row i (z j) = -(T.label i j • T.dir i)
  shift_eq : ∀ i ∈ C, row i shift = T.dir i
  outside : ∀ i ∈ C, ∀ j ∉ C, row i (z j) = 0
  pivot : ∀ i ∉ C, row i (z i) ≠ 0
  orthogonal : ∀ i ∉ C, ∀ j ∉ C, i ≠ j → row i (z j) = 0

namespace Charge

variable {T : Tests I Y} (A : Charge T Z) [Fintype I]

def combine (p : Vec I × F) := (∑ i, p.1 i • A.z i) + p.2 • A.shift

theorem row_eq {p : Vec I × F} (h : A.combine p = 0) (i : I) :
    (∑ j, p.1 j • A.row i (A.z j)) + p.2 • A.row i A.shift = 0 := by
  simpa [combine] using congrArg (A.row i) h

theorem relation [DecidableEq I] {p : Vec I × F} (h : A.combine p = 0) :
    T.Relation A.C p.1 p.2 := by
  intro i hi
  have t := A.row_eq h i
  rw [A.shift_eq i hi,← sum_subset (subset_univ A.C)
    (fun j _ hj => by rw [A.outside i hi j hj,smul_zero]),← add_sum_erase _ _ hi,
    A.self i hi,smul_neg] at t
  have e : (∑ j ∈ A.C.erase i, p.1 j • A.row i (A.z j)) =
      -((∑ j ∈ A.C.erase i, p.1 j * T.label i j) • T.dir i) := by
    rw [sum_smul,← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    obtain ⟨ne,g⟩ := mem_erase.mp hj
    rw [A.off i hi j g (Ne.symm ne),smul_neg,mul_smul]
  rw [e] at t
  rw [sub_smul]
  apply sub_eq_zero.mp
  rw [← neg_eq_zero]
  convert t using 1
  abel

theorem free {p : Vec I × F} (h : A.combine p = 0) (c : ∀ i ∈ A.C, p.1 i = 0)
    (e : p.2 = 0) : p = 0 := by
  classical
  refine Prod.ext (funext fun i => ?_) e
  by_cases hi : i ∈ A.C
  · exact c i hi
  have t := A.row_eq h i
  rw [e,zero_smul,add_zero,sum_eq_single_of_mem i (mem_univ i)] at t
  · exact (smul_eq_zero_iff_left (A.pivot i hi)).mp t
  intro j _ ne
  by_cases hj : j ∈ A.C
  · rw [c j hj,zero_smul]
  rw [A.orthogonal i hi j hj (Ne.symm ne),smul_zero]

noncomputable def encode (t : F → F) : (Vec I × F) →ₗ[F] Z × F × F where
  toFun p := (A.combine p,p.2 - t 1 * ∑ j ∈ T.group A.C 1, p.1 j,
                          p.2 - t 2 * ∑ j ∈ T.group A.C 2, p.1 j)
  map_add' p u := by
    simp [combine,Prod.mk_add_mk,add_smul,sum_add_distrib,mul_add]
    and_intros <;> abel
  map_smul' c p := by
    simp [combine,Prod.smul_mk,smul_add,smul_sum,mul_smul,← mul_sum]
    and_intros <;> ring

theorem injective {t : F → F} (u : T.ConstantOn t) : Function.Injective (A.encode t) := by
  classical
  suffices ker : ∀ p, A.encode t p = 0 → p = 0 from fun p q h =>
    sub_eq_zero.mp (ker _ (by rw [map_sub,h,sub_self]))
  intro p h
  have eq : A.combine p = 0 := congrArg Prod.fst h
  have check (a : F) (ne : a ≠ 0) : p.2 = t a * ∑ j ∈ T.group A.C a, p.1 j := by
    rcases (show ∀ x : F, x ≠ 0 → x = 1 ∨ x = 2 by decide) a ne with rfl|rfl
    · exact sub_eq_zero.mp (congrArg (fun q => q.2.1) h)
    exact sub_eq_zero.mp (congrArg (fun q => q.2.2) h)
  exact (T.kill u (A.relation eq) check).elim (A.free eq)

theorem bound [Module.Finite F Z] (A : Charge T Z) : Fintype.card I ≤ finrank F Z + 1 := by
  choose t u using T.uniform
  have d := LinearMap.finrank_le_finrank_of_injective (A.injective (t := t) u)
  simp only [finrank_prod,finrank_self,finrank_pi] at d
  omega

end Charge
end Mettapedia.Combinatorics.WitnessRigidity.Lift
