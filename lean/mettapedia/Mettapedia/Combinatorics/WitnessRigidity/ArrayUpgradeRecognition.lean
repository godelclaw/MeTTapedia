import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeDeficit

/-!
# When recognizing the column and witnessing a common positive answer are both possible
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}


structure Recognizes (V : Finset (Finset I)) (u : ℕ) : Prop where
  inj : Function.Injective (column V)
  meets : ∀ i j, ∃ T ∈ V, i ∈ T ∧ j ∈ T
  small : ∀ T ∈ V, T.card ≤ u

theorem recognizes (h : ArrayCovers V 2) (hw : ∀ T ∈ V, T.card ≤ u) : Recognizes V u := by
  refine ⟨?_,?_,hw⟩
  · intro i j he
    by_contra hn
    obtain ⟨r,hi,hj⟩ := h.bits hn True False
    exact hj.mp (he ▸ hi.mpr trivial)
  intro i j
  obtain ⟨S,hs,hx,_⟩ := h {i,j} ∅ (by simp) (by
    have := card_insert_le i ({j} : Finset I)
    simpa using this)
  exact ⟨_,hs,hx (by simp),hx (by simp)⟩

theorem Recognizes.positive (h : Recognizes V u) (i : I) :
    0 < (column V i).card := by
  obtain ⟨T,ht,hi,_⟩ := h.meets i i
  exact card_pos.mpr ⟨⟨T,ht⟩,column_mem.mpr hi⟩

theorem Recognizes.rank_lt (h : Recognizes V u) (hd : Deficit V i j) :
    (column V i).card < (column V j).card :=
  lt_of_not_ge fun he => hd.1 (h.inj (eq_of_subset_of_card_le hd.2 he))

def rank (h : Recognizes V u) (i : I) : Fin V.card :=
  ⟨(column V i).card - 1,by
    have hp := h.positive i
    have hh := card_le_univ (column V i)
    rw [Fintype.card_coe] at hh
    omega⟩

theorem Recognizes.distinct (h : Recognizes V u) (hd : Deficit V i j) :
    rank h i ≠ rank h j := by
  intro he
  have hc := congrArg Fin.val he
  simp only [rank] at hc
  have := h.positive i
  have := h.rank_lt hd
  omega

variable [Fintype I]

theorem Recognizes.demand (h : Recognizes V u) :
    Demand (Fintype.card I) V.card u := by
  have hh : Meeting univ (column V) := by
    intro i _ j _
    obtain ⟨T,ht,hi,hj⟩ := h.meets i j
    exact ⟨⟨T,ht⟩,column_mem.mpr hi,column_mem.mpr hj⟩
  have he := ArraySpread.demand h.inj.injOn hh
    (fun x => (column_degree V x).le.trans (h.small _ x.property))
  simpa only [card_univ,Fintype.card_coe] using he

theorem Recognizes.bound (h : Recognizes V u) (hm : V.card ≤ t^2) :
    Fintype.card I ≤ t*u := by
  have hs : (Fintype.card I)^2 ≤ (t*u)^2 :=
    h.demand.pair.trans (by rw [mul_pow]; exact Nat.mul_le_mul_right _ hm)
  exact le_of_not_gt fun h' => hs.not_gt (Nat.pow_lt_pow_left h' (by decide))

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
