import Mettapedia.Combinatorics.WitnessRigidity.MarkedVolumeStars

/-!
# Combining sharp comparisons at each residue modulo three
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth MarkedVolume Priced TaggedWitness
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

def phase (r : ℕ) := if r = 0 then 8 else if r = 1 then 9 else 12

def H (n : ℕ) := 2^(n/3) * phase (n%3)

theorem shift (n q : ℕ) : H (n+3*q) = H n * 2^q := by
  rw [H,H,Nat.add_mul_div_left _ _ (by decide : 0 < 3),Nat.add_mul_mod_self_left,
    pow_add,mul_right_comm]

theorem triple (n : ℕ) : H (n+3) = H n * 2 := by simpa using shift n 1

theorem mono (a b : ℕ) (h : a ≤ b) : H a ≤ H b := by
  have step (n : ℕ) : H n ≤ H (n+1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases low : n < 3
      · interval_cases n <;> decide
      obtain ⟨k,rfl⟩ : ∃ k, n = k + 3 := ⟨n-3,by omega⟩
      rw [triple,show k+3+1=k+1+3 by omega,triple]
      exact Nat.mul_le_mul_right _ (ih _ (by omega : k < k + 3))
  exact Nat.le_induction le_rfl (fun n _ le => le.trans (step n)) b h

theorem compose (a b : ℕ) : H a * H b ≤ 8 * H (a+b) := by
  have small : H (a%3) * H (b%3) ≤ 8 * H (a%3 + b%3) := by
    have r : a%3 < 3 := by omega
    have s : b%3 < 3 := by omega
    interval_cases a%3 <;> interval_cases b%3 <;> decide
  have ha := shift (a%3) (a/3)
  have hb := shift (b%3) (b/3)
  have ht := shift (a%3+b%3) (a/3+b/3)
  rw [show a%3+b%3+3*(a/3+b/3) = a+b by omega] at ht
  rw [Nat.mod_add_div] at ha hb
  rw [ha,hb,ht,pow_add,mul_mul_mul_comm,← mul_assoc 8]
  exact Nat.mul_le_mul_right _ small

end Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
