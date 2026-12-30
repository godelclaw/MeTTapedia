import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionResidue

/-!
# Most columns have minimum degree and lie only in full rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


def heavySites (V : Finset (Finset I)) (d : ℕ) :=
  univ.filter fun i => d < (column V i).card
def shortTests (V : Finset (Finset I)) (k : ℕ) := (univ : Finset (↥V)).filter fun x => x.val.card < k

def irregular (V : Finset (Finset I)) (k d : ℕ) :=
  heavySites V d ∪ (shortTests V k).biUnion Subtype.val

theorem over (V : Finset (Finset I)) (hd : ∀ i, d ≤ (column V i).card) :
    (heavySites V d).card + Fintype.card I*d ≤ ArraySpread.weight univ (column V) := by
  have hh (i : I) : (if d < (column V i).card then 1 else 0)+d ≤ (column V i).card := by
    have := hd i
    split <;> omega
  have he := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul,
    mul_one] at he
  exact he

theorem under (V : Finset (Finset I)) (hw : ∀ T ∈ V, T.card ≤ k) :
    (shortTests V k).card + ArraySpread.weight univ (column V) ≤ k*V.card := by
  have hh (x : ↥V) : (if x.val.card < k then 1 else 0)+degree univ (column V) x ≤ k := by
    rw [column_degree]
    have := hw _ x.property
    split <;> omega
  have he := sum_le_sum (s := univ) (fun x _ => hh x)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_coe,
    smul_eq_mul,smul_eq_mul,mul_one,mul_comm V.card] at he
  rw [weight_eq]
  exact he

theorem irregular_bound (hv : CoverTwo V) (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k) :
    (irregular V k (base (Fintype.card I) k)).card ≤
      (k-1)*slack (Fintype.card I) V.card k := by
  let d := base (Fintype.card I) k
  have ht := sum_le_sum (s := shortTests V k) (fun x hx =>
    show x.val.card ≤ k-1 by have := (mem_filter.mp hx).2; omega)
  rw [sum_const,smul_eq_mul,mul_comm] at ht
  have hh := over V (mandatory hv hk hw)
  have he := under V hw
  have hs : (heavySites V d).card + (shortTests V k).card ≤ slack (Fintype.card I) V.card k := by
    unfold slack d
    omega
  apply (card_union_le ..).trans
  apply (Nat.add_le_add (le_refl _) (card_biUnion_le.trans ht)).trans
  have hf := Nat.mul_le_mul_left (k-1) hs
  rw [mul_add] at hf
  exact le_trans (Nat.add_le_add_right
    (Nat.le_mul_of_pos_left _ (by omega : 0 < k-1)) _) hf

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
