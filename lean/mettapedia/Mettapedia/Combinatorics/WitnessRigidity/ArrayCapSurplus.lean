import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleUniform
import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapNeighbors

/-!
# Near equality leaves few nonmaximal columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


theorem measure (hv : Recognizes V k) (hk : 2 ≤ k) :
    k*(Fintype.card I)^2+(sources V).card*Fintype.card I ≤
      k*(V.card*(k*(k-1)))+2*k*Fintype.card I := by
  have hh := sum_le_sum (s := univ) (fun i _ => extra hv hk i)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← sum_filter,
    sum_const,smul_eq_mul,show (univ.filter fun i => i ∈ sources V) = sources V by simp,
    sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum] at hh
  linarith [Nat.mul_le_mul_left (k*(k-1)) (hv.total univ)]

theorem count (hv : Recognizes V (k+1)) :
    (sources V).card*((sources V).card-1) ≤ V.card*(k*(k-1)) := by
  have ht := ArrayScale.pair_count
    (U := project V (sources V)) (fun i j _ => (restricted hv).meets i j) (restricted hv).small
  rw [Fintype.card_coe] at ht
  exact ht.trans (Nat.mul_le_mul_right _ (project_size ..))

theorem few (hv : Recognizes V k) (hk : 2 ≤ k)
    (ht : 4*k*l ≤ Fintype.card I)
    (he : 2*k*l*(V.card*(k*(k-1))) ≤ (2*k*l+1)*(Fintype.card I)^2)
    (hn : 0 < Fintype.card I) :
    l*(sources V).card ≤ Fintype.card I := by
  have hh := Nat.mul_le_mul_left (2*l) (measure hv hk)
  apply le_of_mul_le_mul_right _ hn
  linarith [Nat.mul_le_mul_right (Fintype.card I) ht]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
