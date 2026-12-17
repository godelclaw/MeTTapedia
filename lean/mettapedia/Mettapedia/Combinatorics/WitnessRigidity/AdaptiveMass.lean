import Mettapedia.Combinatorics.WitnessRigidity.AdaptiveThird

/-!
# A linear query with small total collision count
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Adaptive

open Observation

variable {Y : Type*} {D : Submodule F (Y → F)} {x y : Y}

def mass (A : Finset Y) (f : Y → F) : ℕ := ∑ x ∈ A, ∑ y ∈ A, if f x = f y then 1 else 0

theorem total_mass [Fintype D] (h : Separates D) (A : Finset Y) :
    ∑ f : D, 3 * mass A f.val ≤ ∑ _f : D, (#A*(#A+2)) := by
  classical
  unfold mass
  simp_rw [mul_sum]
  rw [sum_comm]
  have row (x : Y) (hx : x ∈ A) :
      ∑ f : D, ∑ y ∈ A, 3 * (if f.val x = f.val y then 1 else 0 : ℕ) ≤
        (#A+2)*Fintype.card D := by
    rw [sum_comm]
    calc
      _ ≤ ∑ y ∈ A, (Fintype.card D + if y = x then 2 * Fintype.card D else 0) := by
        apply sum_le_sum
        intro y _
        rw [← mul_sum]
        by_cases k : y = x
        · subst y; simp; omega
        rw [ite_eq_right k,add_zero,← sum_filter]
        simpa using third h (Ne.symm k)
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',ite_eq_left hx]; ring
  exact (sum_le_sum row).trans_eq (by rw [sum_const,smul_eq_mul,sum_const,card_univ,smul_eq_mul]; ring)

theorem improve [Fintype D] (h : Separates D) {A : Finset Y} (many : 1 < #A) :
    ∃ f : D, 3 * mass A f.val < #A*(#A+2) := by
  by_contra! p
  apply (total_mass h A).not_gt
  apply sum_lt_sum (fun f _ => p f)
  refine ⟨0,mem_univ _,?_⟩
  have t : mass A (0 : D).val = #A * #A := by simp [mass]
  rw [t]
  nlinarith

end Adaptive
end Mettapedia.Combinatorics.WitnessRigidity
