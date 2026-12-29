import Mettapedia.Combinatorics.WitnessRigidity.LabelSingletons

/-!
# A quadratic charge for singleton buckets and missing labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Y L : Type*} [Fintype L] {g : Ω → Y → L} {t : ℕ}

theorem singleton_charge {s q : ℕ} (ht : 2 ≤ t) (hs : 2*q ≤ s) (c : ℕ) :
    q*s*tick (c = 1) + 2*t*q*s*c ≤ t*s^2 + t*q^2*c^2 := by
  by_cases hc : c = 1
  · subst c
    rw [tick_true rfl]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hs
    nlinarith only [Nat.zero_le (i*(q+j)^2),Nat.zero_le (3*q*j),Nat.zero_le (j^2)]
  rw [tick_false hc,mul_zero,zero_add]
  zify
  nlinarith only [mul_nonneg (Int.natCast_nonneg t)
    (sq_nonneg ((s : ℤ) - q*c))]

theorem singles_bound {f : L → ℕ} {s : ℕ} (ht : 2 ≤ t) (hq : Fintype.card L = t+1)
    (hs : 2*(t+1) ≤ s) (he : ∑ a, f a = s) :
    s * singles f + t*s^2 ≤ t * ((t+1) * squares f) := by
  have hh := sum_le_sum (s := univ) (fun a _ => singleton_charge ht hs (f a))
  rw [sum_add_distrib,← mul_sum,← mul_sum,he,sum_add_distrib,sum_const,
    card_univ,hq,smul_eq_mul,← mul_sum] at hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos t)
  unfold singles squares
  nlinarith only [hh]

theorem failures_bound (g : Ω → Y → L) (S : Finset Y) (w : Ω)
    (ht : 2 ≤ t) (hq : Fintype.card L = t+1)
    (hs : 2*(t+1) ≤ S.card) :
    S.card * failures g S w + t*S.card^2 ≤
      t * ((t+1) * squares (fun a => hits g S a w)) := by
  by_cases ha : ∀ a, hits g S a w ≠ 0
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (failures_le_singles ha)) _).trans
      (singles_bound ht hq hs (hit_total g S w))
  push Not at ha
  obtain ⟨a,ha⟩ := ha
  have hh := missing (f := fun a => hits g S a w) ha hq
  rw [hit_total] at hh
  have he := Nat.mul_le_mul_left S.card (failures_le g S w)
  nlinarith only [he,Nat.mul_le_mul_left (t+1) hh]

theorem failures_five (g : Ω → Y → L) (S : Finset Y) (w : Ω)
    (hq : Fintype.card L = 3) (hs : S.card = 5) :
    failures g S w + 8 ≤ squares (fun a => hits g S a w) := by
  by_cases ha : ∀ a, hits g S a w ≠ 0
  · have hc (c : ℕ) : tick (c = 1) + 4*c ≤ c^2 + 4 := by
      by_cases he : c = 1
      · subst c; simp
      rw [tick_false he]
      zify
      nlinarith only [sq_nonneg ((c : ℤ)-2)]
    have hh := sum_le_sum (s := univ) (fun a _ => hc (hits g S a w))
    rw [sum_add_distrib,← mul_sum,hit_total,hs,sum_add_distrib,sum_const,card_univ,
      hq,smul_eq_mul] at hh
    have hu := failures_le_singles ha
    change singles (fun a => hits g S a w) + 4*5 ≤
      squares (fun a => hits g S a w) + 3*4 at hh
    omega
  push Not at ha
  obtain ⟨a,ha⟩ := ha
  have hh := missing (f := fun a => hits g S a w) (t := 2) ha hq
  rw [hit_total,hs] at hh
  have he := failures_le g S w
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
