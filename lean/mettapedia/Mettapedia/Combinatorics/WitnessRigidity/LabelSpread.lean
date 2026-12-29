import Mettapedia.Combinatorics.WitnessRigidity.LabelAmplify

/-!
# A common bound for missing any label on a fixed set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Ξ Y H L : Type*} [Fintype Ω] [Fintype H]
variable {p : Ω → Y → H} {g : Ξ → Y → L} {s h q t : ℕ}

variable [Nonempty H] [Fintype L] [Fintype Ξ] [DecidableEq H]

def lost (g : Ξ → Y → L) (S : Finset Y) (u : Ξ) := ∃ a, hits g S a u = 0

omit [Fintype Ω] in
theorem spread_one (hg : Regular g q) (hq : 0 < q)
    {w : Ω} {S : Finset Y} (hh : Fintype.card L ≤ 2^t) (ht : 0 < t)
    (hs : 4 * Fintype.card H * q ≤ S.card) (hw : t ≤ (heavy p S w).card) (a : L) :
    Fintype.card L * (S.card * (∑ v, tick (hits (splitLabel p g) S a (w,v) = 0))) ≤
      4 * Fintype.card H * q * Fintype.card (H → Ξ) := by
  let A := heavy p S w
  have he := independent_tests A (fun i u => hits g (cell p S w i) a u = 0)
    (fun i hi => cell_loss hg hq hi a)
  have hp : 0 < 2 * Fintype.card H * q :=
    Nat.mul_pos (Nat.mul_pos (by decide) Fintype.card_pos) hq
  have hc := amplify (ht.trans_le hw) (by linarith only [hs]) hp he
  refine le_trans (Nat.mul_le_mul (hh.trans (Nat.pow_le_pow_right (by decide) hw))
    (Nat.mul_le_mul_left S.card (sum_le_sum (fun v _ => tick_mono absent)))) ?_
  exact hc.trans_eq (by ring)

omit [Fintype Ω] in
theorem spread_all (hg : Regular g q) (hq : 0 < q)
    {w : Ω} {S : Finset Y} (hh : Fintype.card L ≤ 2^t) (ht : 0 < t)
    (hs : 4 * Fintype.card H * q ≤ S.card) (hw : t ≤ (heavy p S w).card) :
    S.card * (∑ v, tick (lost (splitLabel p g) S (w,v))) ≤
      4 * Fintype.card H * q * Fintype.card (H → Ξ) := by
  unfold lost
  refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum fun v _ => tick_exists)) ?_
  rw [sum_comm,mul_sum]
  by_cases hn : Nonempty L
  · have he := sum_le_sum (s := univ) (fun a _ => spread_one hg hq hh ht hs hw a)
    rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at he
    exact Nat.le_of_mul_le_mul_left he Fintype.card_pos
  · have hu : (univ : Finset L) = ∅ := eq_empty_of_forall_notMem fun a _ => hn ⟨a⟩
    rw [hu,sum_empty]
    exact Nat.zero_le _

omit [Fintype Ω] in
theorem spread_fallback (hg : Regular g q) (hq : 0 < q)
    (p : Ω → Y → H) (w : Ω) (S : Finset Y) (hh : Fintype.card L ≤ 2^t) (ht : 0 < t)
    (hs : 4 * Fintype.card H * q ≤ S.card) :
    S.card * (∑ v, tick (lost (splitLabel p g) S (w,v))) ≤
      (S.card * tick ((heavy p S w).card < t) + 4 * Fintype.card H * q) *
        Fintype.card (H → Ξ) := by
  by_cases hw : (heavy p S w).card < t
  · rw [tick_true hw,mul_one,tick_sum]
    exact Nat.mul_le_mul (Nat.le_add_right _ _)
      ((card_filter_le _ _).trans card_univ.le)
  rw [tick_false hw,mul_zero,zero_add]
  exact spread_all hg hq hh ht hs (le_of_not_gt hw)

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
