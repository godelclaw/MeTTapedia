import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandEdges

/-!
# A single estimate valid for all caps and all populations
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

variable [Fintype I]


def fixed (b : ℕ) := 2*((4*((b*b^2)^2)^2:ℕ):ℝ)+2*(b:ℝ)^2+b+2

theorem finite (hv : Recognizes V u) (hn : 2 ≤ Fintype.card I)
    (hb : 21 ≤ b) (hu : 0 < u) (ht : 0 < t) (hm : V.card ≤ t^3) :
    ∃ B, V ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ u) ∧
      ((B.card - V.card : ℕ) : ℝ) ≤
        (bound+46/b)*√V.card+fixed b+6*t := by
  let x := (Fintype.card I:ℝ)/u
  have hp : (0:ℝ) < u := by exact_mod_cast hu
  have he : x*u = Fintype.card I := div_mul_cancel₀ _ hp.ne'
  have hs : x^2 ≤ V.card := by
    have hg : (Fintype.card I:ℝ)^2 ≤ V.card*(u:ℝ)^2 := by exact_mod_cast hv.demand.pair
    rw [← he,mul_pow] at hg
    exact le_of_mul_le_mul_right hg (by positivity)
  have hy : x ≤ √V.card := Real.le_sqrt_of_sq_le hs
  have ht' : 1 ≤ bound+46/b := by
    unfold bound
    linarith [scale.1,show (0:ℝ) ≤ 46/b by positivity]
  have hl := le_mul_of_one_le_left (Real.sqrt_nonneg (V.card:ℝ)) ht'
  by_cases h : b ≤ u
  · by_cases hx : ((4*((b*b^2)^2)^2:ℕ):ℝ) ≤ x
    · obtain ⟨B,h₁,h₂,h₃,h₄⟩ := scale_estimate hv hn hb h ht hm he hx
      refine ⟨B,h₁,h₂,h₃,h₄.trans ?_⟩
      unfold fixed
      linarith [Nat.cast_nonneg (α := ℝ) b,
        Nat.cast_nonneg (α := ℝ) (4*((b*b^2)^2)^2)]
    have hg : Deferred V univ u (2*x*u) := Deferred.defer (by rw [card_univ,mul_assoc,he])
    obtain ⟨B,h₁,h₂,h₃,h₄⟩ := hg.finish hv hn hu ht hm
    have hh : ((B.card - V.card : ℕ) : ℝ) ≤ 2*x+(6*(t:ℝ)+1) := by
      apply le_of_mul_le_mul_right _ hp
      rwa [add_mul]
    refine ⟨B,h₁,h₂,h₃,hh.trans ?_⟩
    unfold fixed
    linarith [sq_nonneg (b:ℝ), Nat.cast_nonneg (α := ℝ) b,Real.sqrt_nonneg (V.card:ℝ)]
  obtain ⟨B,h₁,h₂,h₃,h₄⟩ := narrow_cap hv hn hu he
  refine ⟨B,h₁,h₂,h₃,h₄.trans ?_⟩
  unfold fixed
  linarith [sq_nonneg (b:ℝ),show (u:ℝ) ≤ b by exact_mod_cast (le_of_not_ge h),
    Nat.cast_nonneg (α := ℝ) t,Nat.cast_nonneg (α := ℝ) (4*((b*b^2)^2)^2)]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
