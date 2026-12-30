import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandOptimize

/-!
# A finite bound at the optimized scale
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


theorem scale_estimate (hv : Recognizes V u) (hn : 2 ≤ Fintype.card I)
    (hb : 21 ≤ b) (hu : b ≤ u) (ht : 0 < t) (hm : V.card ≤ t^3)
    (he : x*u = Fintype.card I) (hx : ((4*((b*b^2)^2)^2:ℕ):ℝ) ≤ x) :
    ∃ B, V ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ u) ∧
      ((B.card - V.card : ℕ) : ℝ) ≤
        (bound+46/b)*√V.card+2*(b:ℝ)^2+6*t+1 := by
  have hp : (0:ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have hn' : 0 < (Fintype.card I:ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card I)
  have hx' : 0 < x := pos_of_mul_pos_left (he.symm ▸ hn' : 0 < x*u) hp.le
  have hs : x^2 ≤ V.card := by
    have hg : (Fintype.card I:ℝ)^2 ≤ V.card*(u:ℝ)^2 := by exact_mod_cast hv.demand.pair
    rw [← he,mul_pow] at hg
    exact le_of_mul_le_mul_right hg (by positivity)
  have hy : x ≤ √V.card := Real.le_sqrt_of_sq_le hs
  have hk : 0 < √V.card := hx'.trans_le hy
  let ρ := slope/√V.card
  have hr : 0 < ρ := div_pos (by linarith [scale.1]) hk
  obtain ⟨B,hv,hB,hw,hh⟩ := estimate hv hn hb hu ht hm he hx hr
  have ho := optimum hy (show ρ*√V.card = slope from div_mul_cancel₀ _ hk.ne')
    hr (by omega : 0 < b)
  rw [Real.sq_sqrt (by positivity)] at ho
  refine ⟨B,hv,hB,hw,hh.trans ?_⟩
  unfold amount
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
