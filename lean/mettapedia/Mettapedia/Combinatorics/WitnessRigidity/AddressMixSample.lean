import Mettapedia.Combinatorics.WitnessRigidity.AddressMixFee

/-!
# A short list with all nontrivial binary tests nearly balanced
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {V W : Type} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
variable {Y : Type} {d : ℕ} {u : Y → V}

variable [Fintype Y]

structure Balanced (u : Y → V) (d : ℕ) : Prop where
  size : Fintype.card Y = 500*d
  small : ∀ f : Module.Dual 𝔽 V, f ≠ 0 → ∀ a, (cells u f a).card < 280*d

theorem extreme (hy : Fintype.card Y = 500*d) (f : Module.Dual 𝔽 V)
    (hf : f ≠ 0) (a : 𝔽) (h : 280*d ≤ (cells u f a).card) :
    (6^280*4^220)^d ≤ weight u (f,a) := by
  let p := fun i => f (u i) = a
  let t := (cells u f a).card
  have he : (univ.filter fun i => ¬p i).card + t = 500*d := by
    rw [add_comm,← hy,← card_univ]
    exact card_filter_add_card_filter_not p
  have ha : (∏ i ∈ univ.filter p, fee f a (u i)) = ∏ _i ∈ univ.filter p, (6:ℕ) :=
    prod_congr rfl fun _ h => ite_eq_left (mem_filter.mp h).2
  have hb : (∏ i ∈ univ.filter (fun i => ¬p i), fee f a (u i)) =
      ∏ _i ∈ univ.filter (fun i => ¬p i), (4:ℕ) :=
    prod_congr rfl fun _ h => ite_eq_right (mem_filter.mp h).2
  simp only [weight,ite_eq_right hf]
  rw [← prod_filter_mul_prod_filter_not univ p,ha,hb,prod_const,prod_const]
  change 280*d ≤ t at h
  have hc : 220*d = (t-280*d) + (univ.filter fun i => ¬p i).card := by omega
  rw [mul_pow,← pow_mul,← pow_mul,hc,pow_add,← mul_assoc]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ 6^(280*d)*6^(t-280*d) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le h]; rfl

set_option exponentiation.threshold 550 in
theorem numeric (hd : 0 < d) :
    2^d * 2 * 5^(500*d) < (6^280*4^220)^d := by
  have hh : 2*2*5^500 < 6^280*4^220 := by decide
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left hh hd.ne')
  rw [mul_pow,mul_pow,pow_mul]
  have hh : 2 ≤ 2^d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hd
  gcongr

theorem sample (Y V : Type) [Fintype Y] [AddCommGroup V] [Module 𝔽 V] [Fintype V]
    (hd : 0 < d) (hv : Fintype.card V = 2^d) (hy : Fintype.card Y = 500*d) :
    ∃ u : Y → V, Balanced u d := by
  let _ := dualType V
  let Z := Module.Dual 𝔽 V × 𝔽
  have ht : (∑ u : Y → V, ∑ z : Z, weight u z) <
      Fintype.card (Y → V) * (6^280*4^220)^d := by
    rw [sum_comm]
    apply lt_of_le_of_lt (sum_le_sum (s := (univ : Finset Z)) fun z _ => expected Y z)
    rw [sum_const,card_univ,smul_eq_mul,← mul_assoc,hy]
    rw [mul_comm _ (Fintype.card (Y → V))]
    have hc : Fintype.card Z = 2^d * 2 := by rw [Fintype.card_prod,dual_size,hv]; rfl
    rw [hc]
    exact Nat.mul_lt_mul_of_pos_left (numeric hd) Fintype.card_pos
  by_contra! h
  apply ht.not_ge
  have hh (u : Y → V) : (6^280*4^220)^d ≤ ∑ z : Z, weight u z := by
    have hu : ¬∀ f : Module.Dual 𝔽 V, f ≠ 0 → ∀ a, (cells u f a).card < 280*d :=
      fun he => h u ⟨hy,he⟩
    push Not at hu
    obtain ⟨f,hf,a,he⟩ := hu
    exact (extreme hy f hf a he).trans (single_le_sum (f := weight u)
      (fun _ _ => Nat.zero_le _) (mem_univ _))
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s := (univ : Finset (Y → V))) fun u _ => hh u

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
