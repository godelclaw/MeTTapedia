import Mettapedia.Combinatorics.WitnessRigidity.CommonPhaseMarkers
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Sort

/-!
# A short alternating binomial sum detects divisibility by a prime power
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

def sieve (p q n : ℕ) : ZMod p :=
  ∑ i ∈ range q, (-1)^i * (n.choose i : ZMod p)

theorem shift (hp : p.Prime) (hi : i < p^r) (n : ℕ) :
    ((p^r+n).choose i : ZMod p) = (n.choose i : ZMod p) := by
  rw [Nat.add_choose_eq,Nat.cast_sum,sum_eq_single (0,i)]
  · simp
  · intro v hv hne
    have := mem_antidiagonal.mp hv
    have h₀ : v.1 ≠ 0 := by
      intro he
      apply hne
      exact Prod.ext he (by omega)
    rw [Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr
      (hp.dvd_choose_pow (n := r) h₀ (by omega)),zero_mul]
  · simp

theorem periodic (hp : p.Prime) (r n m : ℕ) :
    sieve p (p^r) (n + p^r*m) = sieve p (p^r) n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,add_comm _ (p^r)]
    refine Eq.trans ?_ ih
    apply sum_congr rfl
    intro i hi
    rw [shift hp (mem_range.mp hi)]

theorem short (h : n < q) (p : ℕ) : sieve p q n = if n = 0 then 1 else 0 := by
  have he := congrArg (fun z : ℤ => (z : ZMod p)) (Int.alternating_sum_range_choose (n := n))
  have ht : (∑ i ∈ range (n+1), (-1)^i * (n.choose i : ZMod p)) =
      if n = 0 then 1 else 0 := by
    split <;> rename_i hh <;> simp only [hh,↓reduceIte,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
          Int.cast_natCast,Int.cast_zero] at he ⊢ <;> exact he
  refine Eq.trans ?_ ht
  apply Eq.symm
  apply sum_subset (range_mono (Nat.succ_le_of_lt h))
  intro i _ hn
  rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hn; omega),Nat.cast_zero,mul_zero]

theorem sieve_eq (hp : p.Prime) (r n : ℕ) :
    sieve p (p^r) n = if p^r ∣ n then 1 else 0 := by
  have hh := periodic hp r (n % p^r) (n / p^r)
  rw [Nat.mod_add_div,short (Nat.mod_lt _ (pow_pos hp.pos _))] at hh
  simpa only [Nat.dvd_iff_mod_eq_zero] using hh

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
