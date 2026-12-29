import Mettapedia.Combinatorics.WitnessRigidity.LabelBinary

/-!
# Two independent chances to hit a given palette entry
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Ξ Y H L : Type*} [Fintype Ω] [Fintype H] [Fintype Ξ] [DecidableEq H]
variable {p : Ω → Y → H} {g : Ξ → Y → L} {q t : ℕ}

omit [Fintype Ω] in
theorem two_chances (hg : Regular g t) (ht : 0 < t) (htq : t ≤ 2*q)
    (hh : Fintype.card H = 4) {S : Finset Y}
    (w : Ω) (hw : 2 ≤ (heavy p S w).card) (a : L) :
    S.card^2 * (∑ v, tick (hits (splitLabel p g) S a (w,v) = 0)) ≤
      256 * q^2 * Fintype.card (H → Ξ) := by
  obtain ⟨A,hA,h2⟩ := exists_subset_card_eq hw
  have he := independent_tests A (fun i u => hits g (cell p S w i) a u = 0)
    (fun i hi => cell_loss hg ht (hA hi) a)
  rw [h2,hh] at he
  have hi := (Nat.mul_le_mul_left (S.card ^ 2)
    (sum_le_sum (s := univ) (fun v _ => tick_mono
      (absent (g := g) (p := p) (S := S) (w := w) (a := a) (v := v))))).trans he
  apply hi.trans
  exact Nat.mul_le_mul_right _ (by nlinarith only [Nat.pow_le_pow_left htq 2])

def Quadratic (g : Ω → Y → L) (q : ℕ) :=
  ∀ S : Finset Y, ∀ a, S.card^2 * (∑ w, tick (hits g S a w = 0)) ≤
    512 * q^2 * Fintype.card Ω

omit [Fintype H] [DecidableEq H] in
theorem two_split {p : Ω → Y → Fin 2} (hp : Collisions p) (hg : Regular g t)
    (ht : 0 < t) (htq : t ≤ 2*q) :
    Quadratic (splitLabel (cross p) g) q := by
  intro S a
  let V := (Fin 2 × Fin 2) → Ξ
  have he (w : Ω × Ω) :
      S.card^2 * (∑ v, tick (hits (splitLabel (cross p) g) S a (w,v) = 0)) ≤
        (S.card^2 * tick ((heavy (cross p) S w).card < 2) + 256*q^2) * Fintype.card V := by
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
  rw [← mul_assoc (512*q^2)]
  apply Nat.mul_le_mul_right
  have hq : 1 ≤ q^2 := by
    have : 1 ≤ q := by omega
    nlinarith
  nlinarith only [hc,Nat.mul_le_mul_right (Fintype.card (Ω × Ω)) hq]

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
