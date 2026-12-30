import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorUpper
import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapFixed

/-!
# The sharp uniform coefficient holds along all integers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

open Real Filter Topology
open ArrayScale (factor pairPrice)
variable {x y z a c C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


theorem eventual_upper (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (uniform m:ℝ) ≤ (1+ε)*√(m:ℝ) := by
  obtain ⟨L,hL⟩ := ArrayAnchor.upper he
  filter_upwards [eventually_ge_atTop L] with m hm
  let r := ⌊(1+ε)*√(m:ℝ)⌋₊
  have hh : ∀ u, 0 < u → AllFit m u r := by
    intro u hu I _ V hn h hv
    obtain ⟨B,hs,hb,hw,hc⟩ := hL I V u hn hu (h.symm ▸ hm) hv
    rw [h] at hc
    exact ⟨B,hs,hb,hw,by rw [h]; exact Nat.le_floor hc⟩
  have ht : uniform m ≤ r :=
    Nat.sInf_le (s := {r | ∀ u, 0 < u → AllFit m u r}) hh
  exact (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))

theorem sharp :
    Tendsto (fun m : ℕ => (uniform m:ℝ)/√(m:ℝ)) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    obtain ⟨k,_,hh⟩ := lower hc
    filter_upwards [hh] with m hm
    exact hm.trans_le (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (price_uniform m (Nat.succ_pos k))) (sqrt_nonneg _))
  intro c hc
  obtain ⟨x,hx,he⟩ := exists_between hc
  filter_upwards [eventual_upper (sub_pos.mpr hx),eventually_gt_atTop (0:ℕ)] with m h hm
  rw [add_sub_cancel] at h
  exact lt_of_le_of_lt ((div_le_iff₀ (by positivity : 0 < √(m:ℝ))).mpr h) he

theorem witnesses (hc : c < 1) :
    ∃ u : ℕ, 3 ≤ u ∧ ∃ M, ∀ m ≥ M, ∃ (I : Type) (_ : Fintype I)
      (V : Finset (Finset I)), 2 ≤ Fintype.card I ∧ V.card = m ∧ Recognizes V u ∧
        ∀ B, V ⊆ B → ArrayCovers B 2 → (∀ T ∈ B, T.card ≤ u) →
          c*√(m:ℝ) < ((B.card-V.card:ℕ):ℝ) := by
  obtain ⟨k,hk,hh⟩ := lower hc
  refine ⟨k+1,by omega,eventually_atTop.mp ?_⟩
  filter_upwards [hh,ready hk,eventually_gt_atTop (0:ℕ)] with m h hm hp
  obtain ⟨I,_,V,he,hv,hc,hb⟩ := worst hm hk
  have := hm.large hk
  refine ⟨I,inferInstance,V,by omega,hv,hc,fun B hs hB hw => ?_⟩
  have ht := (hb _).mp ⟨B,hs,hB,hw,le_rfl⟩
  have hl := price_le ((exact_inverse hm hk _).mpr ht)
  exact ((lt_div_iff₀ (by positivity : 0 < √(m:ℝ))).mp h).trans_le (Nat.cast_le.mpr hl)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
