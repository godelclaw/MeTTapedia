import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPaired
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderBudget

/-!
# Crossing penalties force even unnamed bins to determine the two groups
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

variable [LinearOrder P] [Fintype H] [Fintype P]
  {bin : H → H → P → K} {A : ℝ} (L : Layout H P)

theorem skew_rule (ha : 2 ≤ A) : Oriented (L.frame.price A 1) := by
  intro i p q hn
  rw [L.internal,L.internal,L.offset_flip i p q,Int.cast_neg,ite_eq_right hn,ite_eq_right hn.symm]
  intro hpos
  have hw : (1:ℝ) ≤ Fintype.card (H × P) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (H × P) from ⟨(i,p)⟩)
  have hs : 2 ≤ Frame.scale (H × P) A := by
    unfold Frame.scale
    nlinarith
  have he : L.offset i p q ≠ 0 := by
    intro he
    have hu := L.offset_abs i hn
    rw [he,abs_zero] at hu
    exact (by positivity : (0 : ℤ) < 2 ^ L.label p q).ne hu
  rcases lt_or_gt_of_ne he with h|h
  · have hh : (L.offset i p q : ℝ) ≤ -1 := by exact_mod_cast (show L.offset i p q ≤ -1 by omega)
    have hu := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ Frame.scale (H × P) A)
    split_ifs at hpos <;> linarith
  have hh : 1 ≤ (L.offset i p q : ℝ) := by exact_mod_cast (show 1 ≤ L.offset i p q by omega)
  have hu := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ Frame.scale (H × P) A)
  split_ifs <;> linarith

theorem crossing_rule (ha : 2 ≤ A) (h : Safe (L.frame.price A 1) bin) : Identifies bin := by
  intro i j u v p q hi hu he
  have hw : (1:ℝ) ≤ Fintype.card (H × P) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (H × P) from ⟨(i,p)⟩)
  have hs : L.frame.ceiling A ≤ L.frame.outside A := by
    unfold Frame.outside
    nlinarith [L.frame.ceiling_pos ha]
  rcases h i j u v p q hi hu he with hh|hh
  · exact ⟨congrArg Prod.fst hh.1,congrArg Prod.fst hh.2⟩
  have hc (a b : H) (hn : a ≠ b) :
      L.frame.price A 1 (a,p) (b,q) = -L.frame.outside A := by
    exact ite_eq_right hn
  constructor
  · by_contra hn
    rw [hc _ _ hn] at hh
    linarith [L.frame.upper ha (by norm_num : (0:ℝ) < 1) (j,p) (v,q)]
  by_contra hn
  rw [hc _ _ hn] at hh
  linarith [L.frame.upper ha (by norm_num : (0:ℝ) < 1) (i,p) (u,q)]

theorem compulsory [Fintype K] (ha : 2 ≤ A) (h : Safe (L.frame.price A 1) bin)
    (hh : 3 ≤ Fintype.card H) {r : ℝ} (hr : 0 ≤ r) (hm : r^3 ≤ Fintype.card P) :
    (Fintype.card H : ℝ) * ((Fintype.card H - 1 : ℕ) : ℝ) * r ≤ Fintype.card K :=
  h.budget (skew_rule L ha) (crossing_rule L ha h) hh hr hm

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
