import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mettapedia.Combinatorics.WitnessRigidity.CutFactors

/-!
# Rank obstructions from a set of paired assignments

A submatrix with a constant on the diagonal and a different constant
off the diagonal is nonsingular when the row sum is nonzero.
The width obstruction applies to arbitrary sums of products across
a cut, even with cancellations.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J I K : Type*} [DecidableEq ι] [Fintype J] [Fintype I] [Field K]
  {U V : Finset ι} {f : Finset ι → K} {A : Finset (Finset ι)}

omit [DecidableEq ι] in
theorem paired_rank [DecidableEq I] (l r : I → J → K) (c d : K)
    (diff : c ≠ d) (rows : c - d + Fintype.card I * d ≠ 0)
    (h : ∀ i j, (∑ k, l i k * r j k) = if i = j then c else d) :
    Fintype.card I ≤ Fintype.card J := by
  have hi : LinearIndependent K l := by
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    have he (j : I) : (∑ i, g i) * d + g j * (c-d) = 0 := by
      calc
        _ = ∑ i, (g i * d + if i = j then g i * (c-d) else 0) := by
          simp [sum_add_distrib,sum_mul]
        _ = ∑ i, g i * (∑ k, l i k * r j k) := by
          apply sum_congr rfl
          intro i _
          rw [h]
          by_cases e : i = j <;> simp [e]
          ring
        _ = ∑ k, (∑ i, g i • l i) k * r j k := by
          simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum,mul_assoc]
          rw [sum_comm]
        _ = 0 := by rw [hg]; simp
    intro j
    have e (i : I) : g i = g j := by
      exact mul_right_cancel₀ (sub_ne_zero.mpr diff) (add_left_cancel ((he i).trans (he j).symm))
    have s : (∑ i, g i) = Fintype.card I * g j := by
      calc
        _ = ∑ _ : I, g j := sum_congr rfl fun i _ => e i
        _ = _ := by simp
    have hm := he j
    rw [s] at hm
    exact (mul_eq_zero.mp (show g j * (c-d+Fintype.card I*d) = 0 by
      linear_combination hm)).resolve_right rows
  simpa only [Module.finrank_pi] using hi.fintype_card_le_finrank

theorem FactorsAcross.paired [DecidableEq I] (hf : FactorsAcross J U V f)
    (x y : I → Finset ι) (hx : ∀ i, x i ⊆ U) (hy : ∀ i, y i ⊆ V) (c d : K)
    (diff : c ≠ d) (rows : c - d + Fintype.card I * d ≠ 0)
    (h : ∀ i j, f (x i ∪ y j) = if i = j then c else d) :
    Fintype.card I ≤ Fintype.card J := by
  obtain ⟨l,r,he⟩ := hf
  exact paired_rank (fun i j => l j (x i)) (fun i j => r j (y i)) c d diff rows
    fun i j => (he _ (hx i) _ (hy j)).symm.trans (h i j)

theorem FactorsAcross.identity [DecidableEq I] (hf : FactorsAcross J U V (truth K A))
    (x y : I → Finset ι) (hx : ∀ i, x i ⊆ U) (hy : ∀ i, y i ⊆ V)
    (h : ∀ i j, x i ∪ y j ∈ A ↔ i = j) :
    Fintype.card I ≤ Fintype.card J :=
  hf.paired x y hx hy 1 0 one_ne_zero (by simp) fun i j => by simp [truth,h]

theorem FactorsAcross.exclusion [DecidableEq I] (hf : FactorsAcross J U V (truth K A))
    (x y : I → Finset ι) (hx : ∀ i, x i ⊆ U) (hy : ∀ i, y i ⊆ V)
    (hn : (Fintype.card I : K) ≠ 1) (h : ∀ i j, x i ∪ y j ∈ A ↔ i ≠ j) :
    Fintype.card I ≤ Fintype.card J := by
  refine hf.paired x y hx hy 0 1 zero_ne_one ?_ fun i j => ?_
  · simpa [add_comm,sub_eq_add_neg] using sub_ne_zero.mpr hn
  · by_cases he : i = j <;> simp [truth,h,he]

end Mettapedia.Combinatorics.WitnessRigidity
