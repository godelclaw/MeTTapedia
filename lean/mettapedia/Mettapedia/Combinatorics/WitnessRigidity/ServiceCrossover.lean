import Mettapedia.Combinatorics.WitnessRigidity.ServiceReversal

/-!
# The first reversal occurs with three pooled triples
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
open Finset Service SpliceMasks Isolation
open scoped Classical BigOperators

noncomputable section


def pay (M : Rule 3) (n : ℕ) (p k : ℚ) :=
  ∑ x : Fin n → Word, min (p * ∏ i, load M (x i)) k

theorem pooled_pay (M : Rule 3) (n : ℕ) :
    pooled (load M) 999 n = pay M n 1 (999^n) := by
  simp [pooled,pay]

theorem pay_zero (M : Rule 3) (p k : ℚ) : pay M 0 p k = min p k := by
  simp [pay]

theorem pay_step (M : Rule 3) (n : ℕ) (p k : ℚ) :
    pay M (n+1) p k = ∑ z, pay M n (p * load M z) k := by
  unfold pay
  rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => Word)),Fintype.sum_prod_type]
  simp [Fin.prod_univ_succ,Fin.consEquiv,mul_assoc]

theorem pay_cyclic (n : ℕ) (p k : ℚ) :
    pay cyclic (n+1) p k = 8 * pay cyclic n (p*216) k + 6 * pay cyclic n (p*270) k +
      12 * pay cyclic n (p*1080) k + pay cyclic n (p*3375) k := by
  rw [pay_step]
  exact cyclic_histogram (fun z => pay cyclic n (p*z) k)

theorem pay_pure (n : ℕ) (p k : ℚ) :
    pay pureB (n+1) p k = 8 * pay pureB n (p*216) k + 12 * pay pureB n (p*540) k +
      6 * pay pureB n (p*1350) k + pay pureB n (p*3375) k := by
  rw [pay_step]
  exact pure_histogram (fun z => pay pureB n (p*z) k)

theorem pooled_two :
    pooled (load cyclic) 999 2 = 289250433 ∧ pooled (load pureB) 999 2 = 284858937 := by
  norm_num [pooled_pay,pay_cyclic,pay_pure,pay_zero]

theorem cyclic_three : pooled (load cyclic) 999 3 = 5384775366873 := by
  norm_num [pooled_pay,pay_cyclic,pay_zero]

theorem pure_three : pooled (load pureB) 999 3 = 5603752442277 := by
  norm_num [pooled_pay,pay_pure,pay_zero]

theorem crossover :
    share pureB 1 < share cyclic 1 ∧ share pureB 2 < share cyclic 2 ∧
    share cyclic 3 < share pureB 3 := by
  refine ⟨first_round,?_⟩
  norm_num [share,pooled_two.1,pooled_two.2,cyclic_three,pure_three]

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
