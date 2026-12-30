import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeNecessary
import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapSparse

/-!
# A finite threshold for exact incidence cost
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


def Dense (k m n : ℕ) :=
  let l := k*(k+1)
  4*k*l ≤ n ∧ 2*k*l*(m*(k*(k-1))) ≤ (2*k*l+1)*n^2

theorem Dense.mono (h : Dense k m n) (hm : t ≤ m) (hn : n ≤ s) : Dense k t s :=
  ⟨h.1.trans hn, (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)).trans
    (h.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)))⟩

theorem Dense.few (h : Dense k V.card (Fintype.card I)) (hk : 2 ≤ k)
    (hv : Recognizes V k) : k*(k+1)*(sources V).card ≤ Fintype.card I :=
  ArrayCap.few hv hk h.1 h.2 (lt_of_lt_of_le (by
    have hp : 0 < k := by omega
    positivity) h.1)

theorem tight (hv : Recognizes V (k+1)) (hk : 2 ≤ k) (hn : 2 ≤ Fintype.card I)
    (hr : 3 ≤ r) (hd : Dense k V.card (sources V).card) :
    Fits V (k+1) r ↔ (sources V).card ≤ r*(k+1) := by
  constructor
  · rintro ⟨B,hs,hb,hw,hh⟩
    have hc := (difference (V := V) hb).obligatory
      (fun T ht => hw T (mem_sdiff.mp ht).1)
      (S := sources V) (fun _ hi => mem_sources.mp hi)
    rw [card_sdiff_of_subset hs] at hc
    exact hc.trans (Nat.mul_le_mul_right _ hh)
  intro ht
  have he := (hd.mono (project_size V (sources V)) (Fintype.card_coe (sources V)).ge).few hk
    (restricted hv)
  rw [Fintype.card_coe] at he
  apply sparse hv hn hr ht
  apply le_of_mul_le_mul_right _ (Nat.succ_pos k)
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
