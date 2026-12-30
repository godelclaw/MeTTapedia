import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandEdges
import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorFinish

/-!
# Finite extension for every positive cap at the chosen scale
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {P : Finset (Finset J)} {τ : J → Fin r} {G : Finset I}
variable {F : Finset J → Mask r l → Fin t → Finset I}
variable {Z : I → Finset J} {X Y : Finset J}

variable {z : I → ℕ} {H : Finset I}

variable [Fintype I] {o : I}


theorem complete (hv : Recognizes V u) (hn : 2 ≤ Fintype.card I)
    (hu : 0 < u) (hb : 6 ≤ b) (hp : b = 6*p) (hs : unitSize b ^ 2 ≤ s)
    (hm : V.card ≤ (unitSize b*s)^2) :
    ∃ B, V ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ u) ∧
      b*(B.card-V.card) ≤ (b+29)*(unitSize b*s) := by
  by_cases h : b ≤ u
  · obtain ⟨B,hv',hB,hw,hh⟩ := finite_large hv hn hb hp hs h hm
    refine ⟨B,hv',hB,hw,?_⟩
    rw [scale_eq]
    linarith [Nat.mul_le_mul_left b hh]
  let q := (Fintype.card I:ℝ)/u
  have he : q*u = Fintype.card I :=
    div_mul_cancel₀ _ (by exact_mod_cast hu.ne')
  obtain ⟨B,hv',hB,hw,hh⟩ := narrow_cap hv hn hu he
  have hn' := hv.bound hm
  have hq : q ≤ ((unitSize b*s:ℕ):ℝ) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < u by exact_mod_cast hu)
    rw [he]
    exact_mod_cast hn'
  have hc : B.card-V.card ≤ unitSize b*s+u+2 := by
    have := hh.trans (add_le_add_left (add_le_add_left hq (u:ℝ)) 2)
    exact_mod_cast this
  have hs' := lt_of_lt_of_le (pow_pos (unit_pos (show 0 < b by omega)) 2) hs
  have h₁ : b ≤ b*scaleW b s := Nat.le_mul_of_pos_right _ (scale_large hb hs').1
  have h₂ : u+2 ≤ 29*(b*scaleW b s) := by omega
  refine ⟨B,hv',hB,hw,?_⟩
  rw [scale_eq] at hc ⊢
  linarith [Nat.mul_le_mul_left b hc,Nat.mul_le_mul_left b h₂]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
