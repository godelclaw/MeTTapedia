import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeCombine

/-!
# Two tests per residual object up to a cube-root error
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}


theorem degree_le {Z : I → Finset J} {x : J} (hs : ∀ i, x ∈ Z i → i ∈ T) :
    degree S Z x ≤ T.card :=
  card_le_card fun i hi => hs i (mem_filter.mp hi).2

theorem Recognizes.total (h : Recognizes V u) (S : Finset I) :
    ∑ i ∈ S, (column V i).card ≤ V.card*u := by
  have hh : ∀ x, degree S (column V) x ≤ u := by
    intro x
    exact (degree_le (T := x.val) (fun _ hi => column_mem.mp hi)).trans (h.small _ x.property)
  simpa only [ArraySpread.weight,Fintype.card_coe] using total_le hh

theorem heavy_bound (h : Recognizes V u) (S : Finset I)
    (ht : 0 < t) (hm : V.card ≤ t^3) :
    (S \ low S (column V) (t^2)).card ≤ t*u := by
  have he : (S \ low S (column V) (t^2)).card*t^2 ≤ V.card*u := by
    apply le_trans _ (h.total (S \ low S (column V) (t^2)))
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
    exact le_of_not_ge fun hc => hn (mem_filter.mpr ⟨hs,hc⟩)
  apply le_of_mul_le_mul_right _ (show 0 < t^2 by positivity)
  exact he.trans ((Nat.mul_le_mul_right u hm).trans_eq (by ring))

theorem two_digits (h : Recognizes V u) (S : Finset I)
    (hu : 0 < u) (ht : 0 < t) (hm : V.card ≤ t^3) :
    ∃ B, Partial V S u B ∧ B.card*u < 2*S.card+6*t*u := by
  let T := low S (column V) (t^2)
  obtain ⟨A,ha,hA⟩ := weight_code (S := T) h hu ht (show 0 < 2 by decide)
    (fun _ hi => (mem_filter.mp hi).2)
  obtain ⟨B,hb,hB⟩ := weight_code (S := S \ T) h hu ht (show 0 < 3 by decide)
    (fun i _ => (card_le_univ (column V i)).trans ((Fintype.card_coe V).le.trans hm))
  refine ⟨_,ha.join hb,?_⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_right u (card_union_le ..))
  have hg : (S \ T).card ≤ t*u := heavy_bound h S ht hm
  have hs : (S \ T).card + T.card = S.card :=
    card_sdiff_add_card_eq_card (filter_subset ..)
  have he : t*(u-1) < t*u := Nat.mul_lt_mul_of_pos_left (by omega) ht
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
