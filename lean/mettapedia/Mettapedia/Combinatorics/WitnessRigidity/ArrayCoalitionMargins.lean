import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionDegree

/-!
# Robust positive and joint negative observations from an incidence budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


structure Budget (V : Finset (Finset I)) (k d s : ℕ) : Prop where
  cover : CoverTwo V
  cap : ∀ T ∈ V, T.card ≤ k
  valid : 2 ≤ k
  degree : ∀ i, d ≤ (column V i).card
  spare : ∑ i, excess V d i ≤ s

theorem budget (hv : CoverTwo V) (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k) :
    Budget V k (base (Fintype.card I) k) (slack (Fintype.card I) V.card k) :=
  ⟨hv,hw,hk,mandatory hv hk hw,sum_slack hv hk hw⟩

theorem Budget.each (h : Budget V k d s) (i : I) : (column V i).card ≤ d+s := by
  have ht := (single_le_sum (f := excess V d) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.spare
  unfold excess at ht
  omega

theorem Budget.coalition (h : Budget V k d s) (i : I) (S : Finset I) :
    Fintype.card I ≤ S.card+1+(k-2)*(d+s)+(privateRows V i S).card :=
  (outsiders h.cover h.valid h.cap i S).trans (by gcongr; exact h.each i)

theorem Budget.both (h : Budget V k d s) (hn : i ≠ j) :
    (column V i).card + (column V j).card ≤ 2*d+s := by
  have ht := (sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset I))
    (fun x _ _ => Nat.zero_le (excess V d x))).trans h.spare
  rw [sum_pair hn] at ht
  unfold excess at ht
  omega

theorem Budget.zeros (h : Budget V k d s) (hn : i ≠ j) :
    V.card ≤ 2*d+s+((column V i ∪ column V j)ᶜ : Finset (↥V)).card := by
  have := (card_union_le ..).trans (h.both hn)
  rw [card_compl,Fintype.card_coe]
  omega

theorem Budget.directed (h : Budget V k d s) (hn : i ≠ j) :
    2*Fintype.card I ≤ 4+(k-2)*(2*d+s)+k*(privateRows V i {j}).card := by
  have he : privateRows V i {j} = column V i \ column V j := by
    ext x
    simp [privateRows,mem_exposed,rivals,hn,column_mem]
  have hx := le_card_sdiff (column V j) (column V i)
  have hc : 2*(column V i).card ≤ 2*d+s+(privateRows V i {j}).card := by
    rw [he]
    have := h.both hn
    omega
  have hh := outsiders h.cover h.valid h.cap i {j}
  rw [card_singleton] at hh
  have hk := h.valid
  have ht := congrArg (fun x => x*(privateRows V i {j}).card) (show k-2+2 = k by omega)
  linarith only [hh,Nat.mul_le_mul_left (k-2) hc,ht]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
