import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandFinite

/-!
# Uniform upper coefficient strictly below eleven tenths
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}

variable {f : I → ℕ} {P : Finset ℕ}

variable {D : Finset (Fin b × Fin b)} {z : I → Fin b × Fin b}

open Real

variable {x y δ α β ε ρ κ : ℝ}


theorem overhead_small (he : 0 < ε) :
    ∃ b L : ℕ, 21 ≤ b ∧ ∀ m : ℕ, L ≤ m →
      ∃ t : ℕ, 0 < t ∧ m ≤ t^3 ∧
        (46/(b:ℝ))*√m+fixed b+6*t ≤ ε*√m := by
  obtain ⟨b,hb⟩ := exists_nat_gt (max 21 (138/ε))
  obtain ⟨hb₁,hb₂⟩ := max_lt_iff.mp hb
  have hp : (0:ℝ) < b := by linarith
  have hb' : (46:ℝ)/b ≤ ε/3 := by
    rw [div_le_iff₀ hp]
    linarith [(div_lt_iff₀ he).mp hb₂]
  let z := max (3*fixed b/ε) (max (1/((ε/3)/12)^3) (16/(ε/3)))
  obtain ⟨L,hL⟩ := exists_nat_gt (z^2)
  refine ⟨b,L,by exact_mod_cast hb₁.le,?_⟩
  intro m hm
  have hh : z^2 < (m:ℝ) := hL.trans_le (by exact_mod_cast hm)
  have hz : z ≤ √m := Real.le_sqrt_of_sq_le hh.le
  obtain ⟨h₁,hg⟩ := max_le_iff.mp hz
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp hg
  rw [div_le_iff₀ he] at h₁
  rw [div_le_iff₀ (by positivity),mul_comm] at h₂ h₃
  have hm' : 0 < m := by exact_mod_cast (sq_nonneg z).trans_lt hh
  obtain ⟨a,t,ht,hc,ha,hk⟩ := ArrayUpgrade.rounded (show 0 < ε/3 by positivity) hm' h₂ h₃
  have ha' : √2 * √m ≤ (a:ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast ha⟩
  refine ⟨t,ht,hc,?_⟩
  push_cast at hk
  linarith [mul_le_mul_of_nonneg_right hb' (Real.sqrt_nonneg (m:ℝ))]

theorem uniform (he : 0 < ε) :
    ∃ L : ℕ, ∀ (I : Type) [Fintype I] (V : Finset (Finset I)) (u : ℕ),
      2 ≤ Fintype.card I → 0 < u → L ≤ V.card → Recognizes V u →
      ∃ B, V ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ u) ∧
        ((B.card - V.card : ℕ) : ℝ) ≤ (bound+ε)*√V.card := by
  obtain ⟨b,L,hb,hL⟩ := overhead_small he
  refine ⟨L,fun I _ V u hn hu hm h => ?_⟩
  obtain ⟨t,ht,hc,he⟩ := hL V.card hm
  obtain ⟨B,h₁,h₂,h₃,h₄⟩ := finite h hn hb hu ht hc
  exact ⟨B,h₁,h₂,h₃,h₄.trans (by linarith)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
