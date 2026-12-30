import Mathlib.Algebra.Order.Floor.Div
import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionRows

/-!
# Schönheim slack bounds the sum of all excess column weights
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


def base (n k : ℕ) := (n-1) ⌈/⌉ (k-1)
def benchmark (n k : ℕ) := (n*base n k) ⌈/⌉ k
def slack (n m k : ℕ) := k*m-n*base n k

omit [Fintype I] in
theorem rounding (n : ℕ) (hk : 0 < k) : k*(n ⌈/⌉ k) < n+k := by
  by_contra! h
  have he : n ≤ k*((n ⌈/⌉ k)-1) := by
    rw [Nat.mul_sub_one]
    omega
  have ht := (ceilDiv_le_iff_le_mul hk).mpr he
  have hh : n ⌈/⌉ k = 0 := by omega
  rw [hh,mul_zero] at h
  omega

theorem mandatory (hv : CoverTwo V) (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k) (i : I) :
    base (Fintype.card I) k ≤ (column V i).card := by
  have hh := outsiders hv hk hw i ∅
  simp only [privateRows,exposed,notMem_empty,false_implies,implies_true,filter_true,
    card_empty] at hh
  apply (ceilDiv_le_iff_le_mul (by omega : 0 < k-1)).mpr
  rw [show k-1 = k-2+1 by omega,add_mul,one_mul]
  omega

theorem total (V : Finset (Finset I)) (hw : ∀ T ∈ V, T.card ≤ k) :
    ∑ i, (column V i).card ≤ k*V.card := by
  have hh : ∀ x, degree univ (column V) x ≤ k := by
    intro x
    exact (column_degree V x).le.trans (hw _ x.property)
  simpa only [ArraySpread.weight,Fintype.card_coe,mul_comm] using total_le hh

theorem schoenheim (hv : CoverTwo V) (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k) :
    benchmark (Fintype.card I) k ≤ V.card := by
  apply (ceilDiv_le_iff_le_mul (by omega : 0 < k)).mpr
  have hh := sum_le_sum (s := univ) (fun i _ => mandatory hv hk hw i)
  rw [sum_const,card_univ,smul_eq_mul] at hh
  exact hh.trans (total V hw)

theorem sum_slack (hv : CoverTwo V) (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k) :
    ∑ i, excess V (base (Fintype.card I) k) i ≤ slack (Fintype.card I) V.card k := by
  have hh := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun i _ => Nat.sub_add_cancel (mandatory hv hk hw i))
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hh
  have := total V hw
  unfold excess slack
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
