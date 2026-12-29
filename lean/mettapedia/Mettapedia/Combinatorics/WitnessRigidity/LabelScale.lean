import Mettapedia.Combinatorics.WitnessRigidity.LabelEnvelope

/-!
# Equal class sizes and the finite coupon scale
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {Y L : Type*} [Fintype Y] {g : Y → L} {S T : Finset Y}

variable [Fintype L] {c : ℝ}

theorem equal_sizes (hg : Balanced g) (hd : Fintype.card L ∣ Fintype.card Y) (a : L) :
    sizeOfClass g a * Fintype.card L = Fintype.card Y := by
  obtain ⟨k,hk⟩ := hd
  have he : (∑ i, sizeOfClass g i) = ∑ _ : L, k := by
    rw [class_sum,hk,sum_const,card_univ,smul_eq_mul]
  have hh : sizeOfClass g a = k := by
    rcases lt_trichotomy (sizeOfClass g a) k with h|h|h
    · have hle (b : L) : sizeOfClass g b ≤ k := by have := hg b a;omega
      exact False.elim ((sum_lt_sum (s := univ) (fun b _ => hle b) ⟨a,mem_univ _,h⟩).ne he)
    · exact h
    · have hle (b : L) : k ≤ sizeOfClass g b := by have := hg a b;omega
      exact False.elim ((sum_lt_sum (s := univ) (fun b _ => hle b) ⟨a,mem_univ _,h⟩).ne he.symm)
  rw [hh,hk,mul_comm]

omit [Fintype L] [Fintype Y] in
theorem quarter {m q a s : ℝ} (hq : 2 ≤ q) (ha : 0 ≤ a)
    (he : a * q = m) (hs : 4*s ≤ m) :
    a * (1+4/q) ≤ (4/q) * (m-s) := by
  have hp : 0 < q := by linarith
  field_simp
  nlinarith

omit [Fintype Y] in
theorem unit_intensity (hq : 0 < (Fintype.card L:ℝ))
    (h : (S.card:ℝ) * c ≤ Real.log (Fintype.card L)) :
    1 ≤ intensity L S.card c := by
  unfold intensity
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,one_le_div (Real.exp_pos _)]
  exact (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log hq)

theorem quarter_lower (hg : Balanced g) (hd : Fintype.card L ∣ Fintype.card Y)
    (hq : 2 ≤ (Fintype.card L:ℝ)) (hs : T.card = S.card + 1)
    (hm : 4*(S.card:ℝ) ≤ Fintype.card Y)
    (hl : 4*(S.card:ℝ) ≤ Fintype.card L * Real.log (Fintype.card L)) :
    (T.card : ℝ) / 2 ≤ risk g T := by
  have hp : 0 < (Fintype.card L:ℝ) := by linarith
  have hi : 1 ≤ intensity L S.card (4 / Fintype.card L) := by
    apply unit_intensity hp
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith
  apply le_trans _ (value_low (c := 4/Fintype.card L) (by positivity) hs
    (fun a => quarter hq (by positivity) (by exact_mod_cast equal_sizes hg hd a) hm))
  rw [← mul_div_assoc,le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) T.card)]

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
