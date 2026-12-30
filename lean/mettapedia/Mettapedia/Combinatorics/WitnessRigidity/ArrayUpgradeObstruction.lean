import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeExact

/-!
# No coefficient below one in a uniform square-root extension theorem
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section



theorem obstruction {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (L : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (V : Finset (Finset I)) (u : ℕ),
      2 ≤ u ∧ L*u ≤ Fintype.card I ∧ L ≤ V.card ∧ Recognizes V u ∧
      ∀ B, V ⊆ B → TwoFamilies.ArrayCovers B 2 → (∀ T ∈ B, T.card ≤ u) →
        c * Real.sqrt V.card < ((B.card - V.card : ℕ) : ℝ) := by
  obtain ⟨h,hh⟩ := exists_nat_gt (2*c/(1-c))
  have hh' : c*(h+2) < h := by
    have := (div_lt_iff₀ (by linarith : 0 < 1-c)).mp hh
    linarith
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (L+(h+1)^2+3)
  let : Fact p.Prime := ⟨hpr⟩
  have he := ZMod.card p
  refine ⟨Object (ZMod p) h,inferInstance,chains (ZMod p) h,p*(h+1),?_,?_,?_,
    chain_recognizes he,?_⟩
  · nlinarith
  · simp only [Object,Fintype.card_prod,he,Fintype.card_fin]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · exact le_trans (b := p^2) (by nlinarith) (chain_rows he)
  intro B hs hb hw
  exact scalar hc hh' (by omega : (h+1)^2 ≤ p) (chain_size he) (chain_lower he hs hb hw)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
