import Mettapedia.Combinatorics.WitnessRigidity.SkipProgramOverhead

/-!
# An exponential lower bound with skipped coordinates and arbitrary probe order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipProgram
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad
open scoped Classical

variable {I Q : Type*}

noncomputable section

variable {M : Machine I Q} {x y : Bits I} {s : Q} {t u b k : ℕ}
variable {σ : Fin (b+1) → Q} {G : I → I → Prop}
variable [Fintype I] {C : Type*} {side : I → Bool} {paint : I × I → C}
variable [Fintype Q] [Fintype C] [Nonempty I]

theorem remove_overhead {s b n c : ℕ} (hb : 0 < b) (hn : threshold b c ≤ n)
    (h : 2^(48 * (b+2) * (n / denominator b c)) ≤ (s^(b+1) * scale n b c)^48) :
    2^(n / denominator b c) ≤ s := by
  let m := n / denominator b c
  by_contra! hh
  have he : s^(b+1) < (2^m)^(b+1) :=
    Nat.pow_lt_pow_left hh (by omega)
  have he' : s^(b+1) * scale n b c < (2^m)^(b+1) * 2^m :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (absorb_scale hb hn)) (Nat.mul_lt_mul_of_pos_right he (by positivity))
  have hl := Nat.pow_lt_pow_left he' (by decide : 48 ≠ 0)
  rw [← pow_succ,← pow_mul,← pow_mul] at hl
  have hr : m*((b+1+1)*48) = 48*(b+2)*m := by ring
  rw [hr] at hl
  exact hl.not_ge h

theorem lower (h : Host G side paint k) (hg : SoundRun G M)
    (ha : AcceptsWithin G M (Fintype.card I / 10000))
    (hb : 0 < b) (hk : 2 * Fintype.card I ≤ b*k)
    (hn : threshold b (Fintype.card C) ≤ Fintype.card I) :
    2^(Fintype.card I / denominator b (Fintype.card C)) ≤ Fintype.card Q := by
  apply remove_overhead hb hn
  apply finite_bound h hg ha hb hk
  let c := Fintype.card C
  let m := Fintype.card I / denominator b c
  calc
    _ = denominator b c * m := by unfold m c denominator;ring
    _ ≤ Fintype.card I := Nat.mul_div_le _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipProgram
