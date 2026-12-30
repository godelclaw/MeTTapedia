import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeRounding

/-!
# Uniform upper coefficient from the excess moment
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}


open Real

theorem finite_extension [Fintype I] (h : Recognizes V u)
    (hn : 2 ≤ Fintype.card I) (hu : 0 < u)
    (ht : 0 < t) (hm : V.card ≤ t^3) (hb : 2*V.card ≤ b^2) :
    ∃ B, V ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ u) ∧
      B.card ≤ V.card+(b+1+6*t) := by
  obtain ⟨A,ha,hw,hc⟩ := pooled h hu ht hm hb
  obtain ⟨B,hs,hB,hv,hk⟩ := finish h hn ha hw
  exact ⟨B,hs,hB,hv,by omega⟩

theorem coefficient {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, ∀ (I : Type) [Fintype I] (V : Finset (Finset I)) (u : ℕ),
      2 ≤ Fintype.card I → 0 < u → L ≤ V.card → Recognizes V u →
      ∃ B, V ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ u) ∧
        ((B.card - V.card : ℕ) : ℝ) ≤ (√2+ε)*√V.card := by
  let z := max (1/(ε/12)^3) (16/ε)
  obtain ⟨L,hL⟩ := exists_nat_gt (z^2)
  refine ⟨L,fun I _ V u hn hu hm h => ?_⟩
  have hh : z^2 < (V.card:ℝ) := hL.trans_le (by exact_mod_cast hm)
  have hz : z ≤ √V.card := Real.le_sqrt_of_sq_le hh.le
  have hx := (div_le_iff₀ (by positivity : 0 < (ε/12)^3)).mp ((le_max_left ..).trans hz)
  have hy := (div_le_iff₀ he).mp ((le_max_right ..).trans hz)
  have hp : 0 < V.card := by exact_mod_cast (sq_nonneg z).trans_lt hh
  rw [mul_comm] at hx hy
  obtain ⟨b,t,ht,hc,hb,hk⟩ := rounded he hp hx hy
  obtain ⟨B,hs,hB,hv,hr⟩ := finite_extension h hn hu ht hc hb
  exact ⟨B,hs,hB,hv,le_trans (Nat.cast_le.mpr (by omega)) hk⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
