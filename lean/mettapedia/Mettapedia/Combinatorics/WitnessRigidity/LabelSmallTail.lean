import Mettapedia.Combinatorics.WitnessRigidity.LabelSixTiers

/-!
# Keeping separate the costs of a bad split and two unsuccessful cells
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Ξ Y L : Type*} [Fintype Ω] [Fintype Ξ]
variable {g : Ξ → Y → L} {q t : ℕ}

def SmallTail (g : Ω → Y → L) (q : ℕ) :=
  ∀ S : Finset Y, ∀ a, S.card^2 * (∑ w, tick (hits g S a w = 0)) ≤
    1280 * q^2 * Fintype.card Ω

theorem two_split_small {p : Ω → Y → Fin 2} (hp : Collisions p) (hg : Regular g t)
    (ht : 0 < t) (htq : t ≤ 2*(2*q)) :
    SmallTail (splitLabel (cross p) g) q := by
  intro S a
  let V := (Fin 2 × Fin 2) → Ξ
  have he (w : Ω × Ω) :
      S.card^2 * (∑ v, tick (hits (splitLabel (cross p) g) S a (w,v) = 0)) ≤
        (S.card^2 * tick ((heavy (cross p) S w).card < 2) + 256*(2*q)^2) * Fintype.card V := by
    by_cases hw : (heavy (cross p) S w).card < 2
    · rw [tick_true hw,mul_one]
      apply Nat.mul_le_mul (Nat.le_add_right _ _)
      rw [tick_sum]
      exact (card_filter_le _ _).trans card_univ.le
    rw [tick_false hw,mul_zero,zero_add]
    exact two_chances hg ht htq (by decide) w (le_of_not_gt hw) a
  have hf := sum_le_sum (s := univ) fun w _ => he w
  rw [← mul_sum,← sum_mul,sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at hf
  have hc := hp.cross_scarce S
  rw [Fintype.sum_prod_type,Fintype.card_prod]
  apply hf.trans
  rw [← mul_assoc (1280*q^2)]
  apply Nat.mul_le_mul_right
  have hq : 1 ≤ q^2 := by
    have : 1 ≤ q := by omega
    nlinarith
  nlinarith only [hc,Nat.mul_le_mul_right (Fintype.card (Ω × Ω)) hq]

variable {P : Type*} [Fintype P]

theorem four_small [Fintype Y] [AddCommGroup P] (hq : 0 < q)
    (hp : 2*q ≤ Fintype.card P ∧ Fintype.card P ≤ 4*q) :
    SmallTail (four (Y := Y) (P := P)) q := by
  have he := (regular (I := Y) (L := Fin 2)).collisions (by simp)
  exact two_split_small he regular (by omega) (by omega)

theorem SmallTail.cut {T S : Finset Y} (hg : SmallTail g q)
    (ht : 12288 * q ≤ T.card) (hs : S.card ≤ 2*T.card) (hn : 0 < S.card) (a : L) :
    24 * (∑ w, tick (hits g T a w = 0) : ℕ) ≤ 5 * share q S * Fintype.card Ξ := by
  have he : 24 * (∑ w, tick (hits g T a w = 0)) * S.card ≤ 5 * q * Fintype.card Ξ := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < T.card by omega)
    have hh := Nat.mul_le_mul_right (Fintype.card Ξ) (Nat.mul_le_mul_right q ht)
    have hu := Nat.mul_le_mul_left (T.card * (∑ w, tick (hits g T a w = 0))) hs
    nlinarith only [hh,hu,hg T a]
  rw [share,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr hn)]
  exact_mod_cast he

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
