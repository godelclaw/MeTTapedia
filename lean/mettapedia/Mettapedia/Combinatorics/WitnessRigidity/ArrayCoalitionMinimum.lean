import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeMinimum
import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionLarge

/-!
# Near the Schönheim bound the ordinary pair and four-pattern minima coincide
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


def threshold (k a : ℕ) := k*(k*(k*(a+1)+2))

theorem close (hv : CoverTwo V) (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k)
    (hh : V.card ≤ benchmark (Fintype.card I) k + a) :
    Budget V k (base (Fintype.card I) k) (k*(a+1)) := by
  refine ⟨hv,hw,hk,mandatory hv hk hw, (sum_slack hv hk hw).trans ?_⟩
  have he := rounding (Fintype.card I * base (Fintype.card I) k) (by omega : 0 < k)
  change k*benchmark (Fintype.card I) k < _ at he
  unfold slack
  apply Nat.sub_le_iff_le_add.mpr
  linarith [Nat.mul_le_mul_left k hh]

theorem complete (hv : CoverTwo V) (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k)
    (hh : V.card ≤ benchmark (Fintype.card I) k + a)
    (hn : threshold k a < Fintype.card I) : ArrayCovers V 2 :=
  (close hv hk hw hh).large hn

theorem equal_minima (hk : 2 ≤ k) (hi : 2 ≤ Fintype.card I)
    (hh : pairMinimum I k ≤ benchmark (Fintype.card I) k + a)
    (hn : threshold k a < Fintype.card I) :
    arrayMinimum I k = pairMinimum I k ∧ ArrayUpgrade.minimum I k = pairMinimum I k := by
  obtain ⟨G,hg,he,hw⟩ := pair_min hi hk
  have ha := (complete hg hk hw (he.le.trans hh) hn).at_least hw
  obtain ⟨V,hv,hv'⟩ := ArrayUpgrade.attained hi hk
  have hb : pairMinimum I k ≤ V.card := by
    unfold pairMinimum
    exact Nat.sInf_le ⟨V,fun i j _ => hv.meets i j,rfl,hv.small⟩
  have := ArrayUpgrade.upper hi hk
  omega

/-- The extra hypothesis is an ordinary pair-cover estimate. -/
theorem eventual_minima (hk : 2 ≤ k)
    (h : ∃ a N, ∀ n ≥ N, pairMinimum (Fin n) k ≤ benchmark n k + a) :
    ∃ M, ∀ n ≥ M, arrayMinimum (Fin n) k = pairMinimum (Fin n) k ∧
      ArrayUpgrade.minimum (Fin n) k = pairMinimum (Fin n) k := by
  obtain ⟨a,N,h⟩ := h
  refine ⟨N+threshold k a+2,fun n hn => equal_minima (a := a) hk ?_ ?_ ?_⟩
  · rw [Fintype.card_fin]; omega
  · rw [Fintype.card_fin]; exact h n (by omega)
  rw [Fintype.card_fin]; omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
