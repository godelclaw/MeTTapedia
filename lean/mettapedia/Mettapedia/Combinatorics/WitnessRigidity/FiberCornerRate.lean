import Mettapedia.Combinatorics.WitnessRigidity.FiberCornerCount

/-!
# A linear reserve budget with a positive exponential state rate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
open Finset CrossRead SkipLaw SkipTrace PercentRead FiberMonitor FiberReserve SkipProgram SkipSparse SkipLoad Replication
open scoped Classical

noncomputable section


variable {I A : Type} [Fintype I] {G : I → I → Prop}
variable {V Q : A → Type} [∀ j, AddCancelCommMonoid (V j)]
variable {v : ∀ j, I → V j} {s : ∀ j, V j} {M : ∀ j, Machine I (Q j)}
variable {C : Type} [Fintype C] {side : I → Bool} {paint : I × I → C}
variable {b h r k l D : ℕ}

def denominator (D : ℕ) := 4000000 + FiberReserve.divisor D

def limit (n D : ℕ) := n / denominator D

theorem toll_at (hd : 0 < D) (hn : 4*D ≤ Fintype.card I) :
    2^limit (Fintype.card I) D *
      (RereadGap.ball I (limit (Fintype.card I) D)).card < 2^(Fintype.card I / D) := by
  refine FiberReserve.toll hd hn ?_
  exact (Nat.mul_le_mul_left _ (Nat.le_add_left _ 4000000)).trans
    (Nat.div_mul_le_self (Fintype.card I) (denominator D))

theorem enough (n D : ℕ) :
    7500400*(n/95+101*limit n D) ≤ 79200*n := by
  have hh : limit n D * 4000000 ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (Nat.div_mul_le_self n (denominator D))
  omega

variable [Fintype A] [∀ j, Fintype (Q j)]

theorem cost (hl : 2*l ≤ r) (ha : Fintype.card A ≤ 2^h)
    (ht : 2^h * (RereadGap.ball I h).card ≤ 2^l)
    (hq : ∀ j, Fintype.card (Q j) ≤ 2^l) :
    (RereadGap.ball I h).card * ∑ j, Fintype.card (Q j)^(b+1) ≤ (2^r)^(b+1) := by
  have hh := sum_le_sum (s := univ) (fun j _ => Nat.pow_le_pow_left (hq j) (b+1))
  rw [sum_const,card_univ,smul_eq_mul] at hh
  refine (Nat.mul_le_mul_left _ hh).trans ?_
  rw [← mul_assoc,mul_comm _ (Fintype.card A)]
  have he := (Nat.mul_le_mul_right _ ha).trans ht
  calc
    _ ≤ (2^l)^(b+1) * (2^l)^(b+1) :=
      Nat.mul_le_mul (he.trans (Nat.le_self_pow (by omega) _)) le_rfl
    _ ≤ _ := by
      rw [← mul_pow,← pow_add]
      exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) _

theorem Solves.large [Nonempty I] (hg : Host G side paint k) (ht : Rich G)
    (hb : 2 ≤ b) (hk : Fintype.card I < b*k)
    (hd : D = PercentRead.divisor b (Fintype.card C))
    (hn : D ^ 2 ≤ Fintype.card I) (hn' : 4*(2*D) ≤ Fintype.card I)
    (hm : Solves G v s M (Fintype.card I / 95))
    (hv : ∀ j, Short (v j) (limit (Fintype.card I) (2*D)))
    (ha : Fintype.card A ≤ 2^limit (Fintype.card I) (2*D)) :
    ∃ j, 2^(Fintype.card I / (2*D)) < Fintype.card (Q j) := by
  have hp : 0 < D := hd.symm ▸ divisor_pos _ _
  have hh : 2*(Fintype.card I / (2*D)) ≤ Fintype.card I / D := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm 2,mul_assoc]
    exact Nat.div_mul_le_self _ _
  by_contra! hq
  subst D
  exact (hm.count hg ht hb hk hn hv (enough _ _)).not_ge
    (cost hh ha (toll_at (by omega) hn').le hq)

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
