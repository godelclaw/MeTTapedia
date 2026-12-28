import Mettapedia.Combinatorics.WitnessRigidity.LabelSingle

/-!
# Simultaneous fixed lists for finite collections of tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω X : Type*} [Fintype Ω] [Nonempty Ω]

def Frequent (R : X → Ω → Prop) (S : Finset X) :=
  ∀ x ∈ S, Fintype.card Ω ≤ 8 * ∑ w, tick (R x w)

variable {R : X → Ω → Prop} {S : Finset X}

theorem one_choice (h : Frequent R S) :
    ∃ w, 8 * (S.filter fun x => ¬ R x w).card ≤ 7 * S.card := by
  obtain ⟨w,hw⟩ : ∃ w, S.card ≤ 8 * ∑ x ∈ S, tick (R x w) := by
    by_contra! hbad
    have hh := sum_lt_sum_of_nonempty univ_nonempty (fun w _ => hbad w)
    have hl := sum_le_sum h
    rw [← mul_sum,sum_comm,sum_const,card_univ,smul_eq_mul] at hh
    rw [← mul_sum,sum_const,smul_eq_mul,mul_comm S.card] at hl
    exact (not_lt_of_ge hl) hh
  rw [tick_sum] at hw
  refine ⟨w,?_⟩
  have he := card_filter_add_card_filter_not (s := S) (fun x => R x w)
  omega

def residual (S : Finset X) (R : X → Ω → Prop) {n : ℕ} (f : Fin n → Ω) :=
  S.filter fun x => ∀ i, ¬ R x (f i)

theorem multiple (n : ℕ) (h : Frequent R S) :
    ∃ f : Fin n → Ω, 8^n * (residual S R f).card ≤ 7^n * S.card := by
  induction n generalizing S with
  | zero => exact ⟨Fin.elim0,by simp [residual]⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := one_choice h
    let T := S.filter fun x => ¬ R x w
    have ht : Frequent R T := fun x hx => h x (mem_filter.mp hx).1
    obtain ⟨f,hf⟩ := ih ht
    have he : residual S R (Fin.cons w f) = residual T R f := by
      ext x
      simp only [residual,T,mem_filter,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,and_assoc]
    refine ⟨Fin.cons w f,?_⟩
    rw [he,pow_succ,pow_succ]
    calc
      _ = 8 * (8^n * (residual T R f).card) := by ring
      _ ≤ 8 * (7^n * T.card) := Nat.mul_le_mul_left _ hf
      _ = 7^n * (8 * T.card) := by ring
      _ ≤ 7^n * (7 * S.card) := Nat.mul_le_mul_left _ hw
      _ = _ := by ring

theorem simultaneous {b : ℕ} (hs : S.card ≤ 2^b) (h : Frequent R S) :
    ∃ f : Fin (8*(b+1)) → Ω, ∀ x ∈ S, ∃ i, R x (f i) := by
  obtain ⟨f,hf⟩ := multiple (8*(b+1)) h
  have hp : 7^(8*(b+1)) * S.card < 8^(8*(b+1)) := by
    have hh : 7^8 * 2 ≤ 8^8 := by decide
    calc
      _ < 7^(8*(b+1)) * 2^(b+1) := by
        apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
        exact hs.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      _ ≤ _ := by
        rw [pow_mul,pow_mul 8 8,← mul_pow]
        exact Nat.pow_le_pow_left hh _
  have he : (residual S R f).card = 0 := by
    by_contra! hne
    exact (not_lt_of_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne))) (hf.trans_lt hp)
  refine ⟨f,fun x hx => ?_⟩
  by_contra! hbad
  have hm : x ∈ residual S R f := mem_filter.mpr ⟨hx,hbad⟩
  rw [card_eq_zero.mp he] at hm
  exact notMem_empty x hm

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
