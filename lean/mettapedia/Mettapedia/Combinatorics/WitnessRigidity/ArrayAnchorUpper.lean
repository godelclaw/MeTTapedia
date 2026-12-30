import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorRound

/-!
# Uniform sharp upper coefficient for extending a fixed family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

open Real

variable {x y ε c : ℝ}


theorem upper (he : 0 < ε) :
    ∃ L : ℕ, ∀ (I : Type) [Fintype I] (V : Finset (Finset I)) (u : ℕ),
      2 ≤ Fintype.card I → 0 < u → L ≤ V.card → Recognizes V u →
      ∃ B, V ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ u) ∧
        ((B.card - V.card : ℕ) : ℝ) ≤ (1+ε)*√V.card := by
  obtain ⟨p,hp⟩ := exists_nat_gt (max 1 (35/ε))
  obtain ⟨hp',he'⟩ := max_lt_iff.mp hp
  let b := 6*p
  have hb : 6 ≤ b := by
    have := show 1 < p by exact_mod_cast hp'
    unfold b
    omega
  have hg : (35:ℝ) ≤ ε*b := by
    have ht := (div_lt_iff₀ he).mp he'
    have h : (p:ℝ) ≤ b := by exact_mod_cast (show p ≤ b by unfold b; omega)
    linarith [mul_le_mul_of_nonneg_left h he.le]
  refine ⟨unitSize b ^ 6,fun I _ V u hn hu hL hv => ?_⟩
  obtain ⟨s,hs,hm,hr⟩ := scale_round hb hL
  obtain ⟨B,hv',hB,hw,hh⟩ := complete hv hn hu hb (show b = 6*p from rfl) hs hm
  have hb' : (6:ℝ) ≤ b := by exact_mod_cast hb
  have hh' : (b:ℝ)*((B.card-V.card:ℕ):ℝ) ≤ (b+29:ℝ)*(unitSize b*s) :=
    by exact_mod_cast hh
  refine ⟨B,hv',hB,hw,?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (b:ℝ)^2 by nlinarith)
  linarith only [mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α := ℝ) b),
    mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ b+29 by positivity),
    rate hb' hg (Real.sqrt_nonneg (V.card:ℝ))]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
