import Mettapedia.Combinatorics.WitnessRigidity.LocusPrice

/-!
# Evaluating a monomial count with integer weights
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Locus
open scoped Classical
open Finset Module
variable {I : Type*} [Fintype I] [DecidableEq I]

def factor (n b : ℕ) := ∑ t : Fin (b+1), n ^ (b-t.val)

theorem weighted (b : I → ℕ) (d n : ℕ) (pos : 0 < n) :
    cost b d * n ^ (∑ i, b i) ≤ (∏ i, factor n (b i)) * n ^ d := by
  let f (i : I) (t : Fin (b i + 1)) := n ^ (b i - t.val)
  have w (a : Index b) (h : a ∈ budget b d) :
      n ^ (∑ i, b i) ≤ (∏ i, f i (a i)) * n ^ d := by
    have e : (∑ i, (b i - (a i).val)) + weight a = ∑ i, b i := by
      unfold weight
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel (Nat.le_of_lt_succ (a i).isLt)
    dsimp only [f]
    rw [prod_pow_eq_pow_sum,← pow_add]
    exact Nat.pow_le_pow_right pos (e.symm.le.trans (Nat.add_le_add_left (mem_filter.mp h).2 _))
  have a : ∏ i, factor n (b i) = ∑ t : Index b, ∏ i, f i (t i) := Fintype.prod_sum f
  rw [a,sum_mul]
  have z := sum_le_sum w
  rw [sum_const,nsmul_eq_mul] at z
  exact z.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))

theorem first_factor (n : ℕ) : factor n 1 = n+1 := by
  simp [factor,Fin.sum_univ_succ]

theorem second_factor (n : ℕ) : factor n 2 = n^2+n+1 := by
  simp [factor,Fin.sum_univ_succ,add_assoc]

abbrev Bit (I : Type*) := fun _ : I => (1 : ℕ)

theorem binary_weight (d n : ℕ) (pos : 0 < n) :
    cost (Bit I) d * n ^ Fintype.card I ≤ (n+1)^Fintype.card I * n ^ d := by
  simpa [Bit,first_factor] using weighted (Bit I) d n pos

def mixed (I J : Type*) : I ⊕ J → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)

theorem mixed_weight {J : Type*} [Fintype J] [DecidableEq J] (d n : ℕ) (pos : 0 < n) :
    cost (mixed I J) d * n^(Fintype.card I + 2*Fintype.card J) ≤
      ((n+1)^Fintype.card I * (n^2+n+1)^Fintype.card J) * n^d := by
  simpa [Fintype.prod_sum_type,Fintype.sum_sum_type,mixed,first_factor,second_factor,
    mul_comm 2] using weighted (mixed I J) d n pos

end Mettapedia.Combinatorics.WitnessRigidity.Locus
