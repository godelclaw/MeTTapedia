import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockAverage

/-!
# Finner's inequality over the full degree stars
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead Real ReadProduct FiniteCoupling SkipLaw SkipTrace SkipLoad
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I C : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n k : ℕ} {S T : Finset I} {i j : I} {paint : I × I → C}
variable {x : Bits I}

theorem touch_bound (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (T : Finset I) (i : I) :
    (touches (fun j : T => nb G j.val) i).card ≤ 100 := by
  refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) (hd i)
  intro j hj
  exact mem_nb.mpr (hs _ _ (mem_nb.mp (mem_filter.mp hj).2))

omit [Fintype I] in
theorem fee_depends (S : Finset I) : Depends S (fee S) := by
  intro x y he
  unfold fee star
  rw [ones_eq he]

theorem unlog (T : Finset I) (x : Bits I) (G : I → I → Prop) :
    exp ((∑ j : T, fee (nb G j.val) x) / (↑(100:ℕ))) =
      ∏ j ∈ T, star (nb G j) x := by
  rw [sum_div,exp_sum,← prod_attach T]
  apply prod_congr rfl
  intro i _
  rw [fee,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num),exp_log (star_pos ..)]

theorem full_mean (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (ht : ∀ j ∈ T, (nb G j).card = 100) :
    (𝔼 x : Bits I, ∏ i ∈ T, star (nb G i) x) ≤
      exp (T.card * (-91 * log 2)/100) := by
  have he := read_bound (r := 100) (by decide) (touch_bound hs hd T)
    (fun j => fee_depends (nb G j.val))
  have hh := exp_le_exp.mpr he
  rw [exp_free] at hh
  simp_rw [unlog] at hh
  refine hh.trans (exp_le_exp.mpr ?_)
  rw [Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun j (_ : j ∈ (univ : Finset T)) => fee_le (ht j j.property))

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
