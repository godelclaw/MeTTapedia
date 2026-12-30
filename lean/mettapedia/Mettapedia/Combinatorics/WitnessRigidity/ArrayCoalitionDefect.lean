import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionProfile

/-!
# Bounding the entire private row curve with the excess degree
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


theorem envelope_rows (h : Budget V k d s) (hi : ({i} : Finset I) ∉ V) (t : ℕ) :
    (Fintype.card I-1-(k-2)*(d+s)-t) ≤ visible V i t ∧
    visible V i t ≤ d+s-t := by
  constructor
  · have hl := (maskable hi).lower t
    have hh := cost_lower h.cover h.valid h.cap hi
    have := Nat.mul_le_mul_left (k-2) (h.each i)
    unfold cost at hh
    unfold visible
    omega
  have hc := (cost_upper hi).trans (h.each i)
  have ht := (maskable hi).upper 1 t
  have := h.each i
  unfold cost at hc
  unfold visible
  omega

theorem optimum_curve (hv : CoverTwo V) (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k)
    (hi : ({i} : Finset I) ∉ V)
    (hd : (k-1)*(column V i).card + 1 = Fintype.card I) (t : ℕ) :
    visible V i t = (column V i).card-t := by
  have hh := cost_lower hv hk hw hi
  have hl := cost_upper hi
  have he : cost V i = (column V i).card := by
    rw [show k-1 = k-2+1 by omega,add_mul,one_mul] at hd
    omega
  rw [linear hv hk hw hi (hd.le.trans (Nat.le_add_right ..)),he]

omit [Fintype I] in
theorem no_singletons (hv : CoverTwo V) (hw : ∀ T ∈ V, T.card ≤ k)
    (hm : V.card = pairMinimum I k) (i : I) : ({i} : Finset I) ∉ V := by
  intro hi
  let U := V.erase {i}
  have hh : CoverTwo U := by
    intro x y he
    obtain ⟨T,ht,hx,hy⟩ := hv x y he
    refine ⟨_,mem_erase.mpr ⟨?_,ht⟩,hx,hy⟩
    rintro rfl
    exact he ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
  have hu : pairMinimum I k ≤ U.card := by
    unfold pairMinimum
    exact Nat.sInf_le ⟨U,hh,rfl,fun _ ht => hw _ (mem_of_mem_erase ht)⟩
  have hl : U.card < V.card := card_erase_lt_of_mem hi
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
