import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mettapedia.Combinatorics.WitnessRigidity.Compile

/-!
# Linear independence of optimal systems

A dependency of the linear parts also annihilates the offsets when the
system has a solution. Therefore one row can be removed. This identifies
the least number of rows with the least rank for nonempty relations.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  {a : J → ι → F} {b : J → F} {f : Finset ι → F} {m d r : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem system_truth (a : J → ι → F) (b : J → F) (x : Finset ι) :
    system a b x ≠ 0 ↔ ∀ j, (∑ i ∈ x, a j i) = b j := by simp [system]

omit [Fintype ι] [DecidableEq ι] in
theorem system_indicator (a : J → ι → F) (b : J → F) : Indicator (system a b) := by
  intro x
  unfold system
  split <;> simp

omit [Fintype ι] [DecidableEq ι] [Fintype J] in
theorem rows_subsystem (a : J → ι → F) (b : J → F) (S : Finset J) :
    Rows (fun x => ∀ j ∈ S, (∑ i ∈ x, a j i) = b j) S.card := by
  have he (j) : LinearForm (fun x => (∑ i ∈ x, a j i) - b j) :=
    ⟨-b j,a j,fun _ => sub_eq_neg_add _ _⟩
  have h := Rows.all (U := S) (c := fun _ => 1)
    (R := fun j x => (∑ i ∈ x, a j i) - b j = 0) (fun j _ => (he j).row)
  simpa only [sum_const_nat (m := 1) (fun _ _ => rfl),mul_one,sub_eq_zero] using h

omit [Fintype ι] [DecidableEq ι] in
theorem row_relation {c : J → F} (h : ∑ j, c j • a j = 0) (x : Finset ι) :
    ∑ j, c j * (∑ i ∈ x, a j i) = 0 := by
  have he (i) := congrFun h i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => he i

omit [Fintype ι] [DecidableEq ι] in
theorem row_redundant {c : J → F} (h : ∑ j, c j • a j = 0) {j : J} (hj : c j ≠ 0)
    {z : Finset ι} (hz : system a b z ≠ 0) (x : Finset ι)
    (hx : ∀ k, k ≠ j → (∑ i ∈ x, a k i) = b k) :
    (∑ i ∈ x, a j i) = b j := by
  have he : ∑ k, c k * b k = 0 := by
    simp_rw [← (system_truth a b z).mp hz]
    exact row_relation h _
  have ht : ∑ k, c k * ((∑ i ∈ x, a k i) - b k) = 0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,row_relation h,he,sub_zero]
  rw [sum_eq_single j (fun k _ hn => by rw [hx k hn,sub_self,mul_zero])
    (fun hn => (hn (mem_univ _)).elim)] at ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hj)

omit [DecidableEq ι] in
theorem independent_of_least_rows (hw : 0 < weight (system a b))
    (least : ∀ e < Fintype.card J, ¬ Rows (fun x => system a b x ≠ 0) e) :
    LinearIndependent F a := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  by_contra hj
  obtain ⟨z,hz⟩ := weight_pos.mp hw
  have hlt : (univ.erase j).card < Fintype.card J := by
    rw [← card_univ]
    exact card_lt_card (erase_ssubset (mem_univ j))
  apply least _ hlt
  apply (rows_subsystem a b (univ.erase j)).congr
  intro x
  simp only [mem_erase,mem_univ,and_true,system_truth]
  constructor
  · intro hx k
    by_cases h : k = j
    · exact h.symm ▸ row_redundant hc hj hz x hx
    · exact hx k h
  · exact fun h k _ => h k

/-- Existence of a full row rank presentation at the optimal cost. -/
theorem Indicator.optimal_rank (hf : Indicator f) (hn : Fintype.card ι = d+m)
    (hd : DegreeLE f d) (lo : 2^m ≤ weight f) (hi : 2 * weight f < 3 * 2^m)
    (hr : r = (d+1)/2) :
    ∃ (a : Fin r → ι → F) (b : Fin r → F), LinearIndependent F a ∧ f = system a b := by
  obtain ⟨a,b,rfl⟩ := (hf.affine_system_iff (r := r) hn hd lo hi).mpr (by omega)
  refine ⟨a,b,independent_of_least_rows ((Nat.two_pow_pos m).trans_le lo) ?_,rfl⟩
  intro e he h
  rw [Fintype.card_fin] at he
  have := (hf.rows_iff hn hd lo hi).mp h
  omega

end Mettapedia.Combinatorics.WitnessRigidity
