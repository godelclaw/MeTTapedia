import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionExceptional

/-!
# A common profile outside a bounded set at residues zero and one
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


theorem regular (hv : CoverTwo V) (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k)
    (hi : i ∉ irregular V k (base (Fintype.card I) k)) :
    (column V i).card = base (Fintype.card I) k ∧ ∀ x ∈ column V i, x.val.card = k := by
  refine ⟨le_antisymm ?_ (mandatory hv hk hw i),?_⟩
  · exact le_of_not_gt fun h => hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  intro x hx
  refine le_antisymm (hw _ x.property) (le_of_not_gt fun h => ?_)
  exact hi (mem_union_right _ (mem_biUnion.mpr
    ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,column_mem.mp hx⟩))

theorem common (hv : CoverTwo V) (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k)
    (hd : base (Fintype.card I) k = d)
    (hr : r ≤ 1) (he : (k-1)*d+1 = Fintype.card I+r) :
    ∃ B : Finset I, B.card ≤ (k-1)*slack (Fintype.card I) V.card k ∧
      ∀ i ∉ B, visible V i 0 = d ∧ ∀ t, 0 < t → visible V i t = d-r-t := by
  refine ⟨_,irregular_bound hv hk hw,?_⟩
  intro i hi
  obtain ⟨hc,hh⟩ := regular hv hk hw hi
  rw [hd] at hc
  refine ⟨(no_budget V i).trans hc,fun t ht => ?_⟩
  rcases Nat.eq_zero_or_pos r with h|h
  · have hs : ({i} : Finset I) ∉ V := by
      intro hx
      have := hh ⟨{i},hx⟩ (column_mem.mpr (mem_singleton_self _))
      simp at this
      omega
    rw [optimum_curve hv hk hw hs (by rw [hc,he,h,add_zero]),hc,h,Nat.sub_zero]
  have hr' : r = 1 := by omega
  rw [unit_curve hv hk hw hh (by rw [hc]; omega) ht,hc,hr']

theorem typical (hv : CoverTwo V) (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k)
    (hh : V.card ≤ benchmark (Fintype.card I) k+a)
    (hd : base (Fintype.card I) k = d)
    (hr : r ≤ 1) (he : (k-1)*d+1 = Fintype.card I+r) :
    ∃ B : Finset I, B.card ≤ (k-1)*(k*(a+1)) ∧
      ∀ i ∉ B, visible V i 0 = d ∧ ∀ t, 0 < t → visible V i t = d-r-t := by
  obtain ⟨B,hb,hc⟩ := common hv hk hw hd hr he
  refine ⟨B,hb.trans (Nat.mul_le_mul_left _ ?_),hc⟩
  have ht := rounding (Fintype.card I*base (Fintype.card I) k) (by omega : 0 < k)
  change k*benchmark (Fintype.card I) k < _ at ht
  apply Nat.sub_le_iff_le_add.mpr
  linarith [Nat.mul_le_mul_left k hh]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
