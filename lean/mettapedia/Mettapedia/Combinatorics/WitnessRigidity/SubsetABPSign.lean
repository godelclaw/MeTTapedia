import Mettapedia.Combinatorics.WitnessRigidity.SubsetABPTwist
import Mettapedia.Combinatorics.WitnessRigidity.PermutationCutsAlternating

/-!
# The inversion twist at minus one equals the permutation sign
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
open Finset EdgeWidth CutChain PermutationCuts
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

noncomputable section

open Equiv Perm

theorem aux (p : Perm (Fin n)) : sign p = signAux p := by
  induction p using swap_induction_on with
  | one => rw [map_one,signAux_one]
  | swap_mul p i j e ih => rw [map_mul,sign_swap e,signAux_mul,signAux_swap e,ih]

theorem parity (p : Perm (Fin n)) : sign p = (-1 : ℤˣ) ^ inversions p := by
  have g : finPairsLT n = (univ : Finset (Fin n)).sigma (fun i => front n i.val) := by
    ext x
    simp only [mem_finPairsLT,mem_sigma,front,mem_filter,mem_univ,true_and,Fin.lt_def]
  rw [aux,signAux,g,prod_sigma,inversions,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  rw [← prod_const,prod_filter]
  apply prod_congr rfl
  intro j hj
  have a : j < i := (mem_filter.mp hj).2
  have b : p i ≠ p j := p.injective.ne a.ne'
  simp only [show p i < p j ↔ p i ≤ p j from ⟨le_of_lt,fun h => lt_of_le_of_ne h b⟩]

theorem determinant :
    series (twist n (-1 : K)) = (alternating K : (Fin n → Fin n) → K) := by
  ext x
  rw [twisted,alternating]
  by_cases a : Function.Bijective x
  · rw [ite_eq_left a,dite_eq_left a,parity]
    simp
  rw [ite_eq_right a,dite_eq_right a]

end

end Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
