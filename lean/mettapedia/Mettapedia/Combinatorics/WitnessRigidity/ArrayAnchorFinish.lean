import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorParameters

/-!
# Paying once for all exceptional columns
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


theorem finish_all (hv : Recognizes V u) (hn : 2 ≤ Fintype.card I)
    (hu : 0 < u) (hs : 0 < s) (hm : V.card ≤ s^3)
    (ha : Partial V H u A) :
    ∃ B, V ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ u) ∧
      (B.card-V.card)*u ≤ (A.card+6*s+1)*u + 2*(univ \ H).card := by
  obtain ⟨C,hc,hC⟩ := two_digits hv (univ \ H) hu hs hm
  obtain ⟨B,hv',hb,hw,hb'⟩ := ArrayUpgrade.finish hv hn (ha.combine hc) (ha.join hc).small
  have hh : B.card-V.card ≤ A.card+C.card+1 := by
    have := card_union_le A C
    omega
  exact ⟨B,hv',hb,hw,by linarith [Nat.mul_le_mul_right u hh]⟩

theorem finite_large (hv : Recognizes V u) (hn : 2 ≤ Fintype.card I)
    (hb : 6 ≤ b) (hp : b = 6*p) (hs : unitSize b ^ 2 ≤ s)
    (hu : b ≤ u) (hm : V.card ≤ (unitSize b*s)^2) :
    ∃ B, V ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ u) ∧
      B.card-V.card ≤ (b+29)*b*scaleW b s := by
  have hb' : 0 < b := by omega
  have hu' : 0 < u := by omega
  have hs' := lt_of_lt_of_le (pow_pos (unit_pos hb') 2) hs
  have he : s ≤ b*scaleW b s :=
    (scale_large hb hs').2.2.trans (Nat.le_mul_of_pos_left _ hb')
  have he' : (6*s+1)*u ≤ 7*b*scaleW b s*u := by
    apply Nat.mul_le_mul_right
    linarith
  by_cases hl : unitSize b*s*u ≤ 2*Fintype.card I
  · obtain ⟨H,hh,A,ha,hA⟩ := high hv (by omega) hb hp hs hu hm hl
    obtain ⟨B,hv',hB,hw,hc⟩ := finish_all hv hn hu' hs' (cube_room hs hm) ha
    refine ⟨B,hv',hB,hw,?_⟩
    apply le_of_mul_le_mul_right _ hu'
    linarith only [hc,hh,he', Nat.mul_le_mul_right u hA]
  have ha : Partial V ∅ u ∅ := ⟨by simp,by simp⟩
  obtain ⟨B,hv',hB,hw,hc⟩ := finish_all hv hn hu' hs' (cube_room hs hm) ha
  simp only [card_empty,zero_add,sdiff_empty,card_univ] at hc
  rw [scale_eq] at hl
  refine ⟨B,hv',hB,hw,?_⟩
  apply le_of_mul_le_mul_right _ hu'
  linarith [Nat.zero_le (b*scaleW b s*u)]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
