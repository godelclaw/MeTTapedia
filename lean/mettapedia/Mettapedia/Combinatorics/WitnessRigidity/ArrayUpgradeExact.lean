import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeSufficient

/-!
# Exact extension threshold on chains of length at most the field size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies

variable {F : Type} [Field F] [Fintype F] {h p r t u : ℕ}

variable {i j : Object F h} {V A B : Finset (Finset (Object F h))}


theorem chain_iff (hp : Fintype.card F = p) (hp' : 3 ≤ p) (hh : 0 < h) (hh' : h < p) :
    (∃ B, chains F h ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ p*(h+1)) ∧
      B.card ≤ (chains F h).card+r) ↔ p*h ≤ r*(h+1) := by
  constructor
  · rintro ⟨B,hs,hb,hw,hc⟩
    exact (chain_lower hp hs hb hw).trans (Nat.mul_le_mul_right _ (by omega))
  intro hc
  have hr : h ≤ r := by
    apply le_of_mul_le_mul_right _ (show 0 < h+1 by omega)
    rw [mul_comm]
    exact (Nat.mul_le_mul_right h hh').trans hc
  exact chain_upper hp hp' hr (hh.trans_le hr) hc

theorem scalar {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hh : c*(h+2) < h) (hp : (h+1)^2 ≤ p) (hu : m ≤ p^2+p*(h+1))
    (hr : p*h ≤ r*(h+1)) : c*Real.sqrt m < r := by
  have hp' : ((h:ℝ)+1)^2 ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := lt_of_lt_of_le (by positivity) hp'
  have hu' : (m:ℝ) ≤ (p:ℝ)^2+p*(h+1:ℝ) := by exact_mod_cast hu
  have hr' : (p:ℝ)*h ≤ (r:ℝ)*(h+1:ℝ) := by exact_mod_cast hr
  have hs : Real.sqrt m ≤ (p:ℝ)+(h+1:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith⟩
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (h:ℝ)+1 by positivity)
  calc
    _ ≤ c*((p:ℝ)+(h+1:ℝ))*(h+1:ℝ) := by gcongr
    _ ≤ c*((p:ℝ)*(h+2:ℝ)) := by nlinarith [mul_le_mul_of_nonneg_left hp' hc]
    _ = (p:ℝ)*(c*(h+2:ℝ)) := by ring
    _ < _ := (mul_lt_mul_of_pos_left hh hp0).trans_le hr'

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
