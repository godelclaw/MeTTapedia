import Mettapedia.Combinatorics.WitnessRigidity.AdvicePrefix

/-!
# Quantitative random-list bounds on uniquely satisfiable formulas
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead PrefixFormula.Scale
open scoped Classical

noncomputable section

theorem loss_rate {v n d k r : ℕ} (hv : 1 ≤ v) (hn : 4 ≤ n)
    (ht : 13 ≤ labels v) (hu : n ≤ labels v ^ 2)
    (hl : (8*d+2) * labels v + r ≤ n) (hk : k ≤ length v n ^ d) :
    loss k (2^labels v) n ≤ 1 / 2^r := by
  have hb := hk.trans (Nat.pow_le_pow_left (exp_bound hv hn ht hu) _)
  have he : k * 2^labels v * (2^labels v - 1) * 2^r ≤ 2^n := by
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hb)
      (Nat.sub_le (2^labels v) 1))) ?_
    rw [← pow_mul,← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  unfold loss
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast he

theorem mixed_rate {v n d k r D : ℕ} (hv : 1 ≤ v) (hn : 4 ≤ n)
    (ht : 13 ≤ labels v) (hu : n ≤ labels v ^ 2)
    (hl : (8*d+2) * labels v + r ≤ n) (hk : k ≤ length v n ^ d) :
    mixed v D k (2^labels v) n ≤ tail v D + 1 / 2^r := by
  apply add_le_add_right
  refine (mul_le_of_le_one_left ?_ (sub_le_self _ (Real.exp_pos _).le)).trans
    (loss_rate hv hn ht hu hl hk)
  unfold loss
  positivity

variable {J K A : Type} [Fintype J] [Fintype K] [Fintype A]
variable {v n d r D : ℕ} {R : Bits J → Prop} {H : Bits J → Bits (Fin n) → Prop}
variable {Q : A → Type} [∀ a, Fintype (Q a)] {M : ∀ a, Machine J (Q a)}
variable {out : ∀ a, Q a → Option K} {F : A → K → Finset (Bits (Fin n))}

theorem InputLaws.random (h : InputLaws D d v n R H)
    (hv : 1 ≤ v) (hn : 4 ≤ n) (ht : 13 ≤ labels v) (hu : n ≤ labels v ^ 2)
    (hl : (8*d+2) * labels v + r ≤ n) (hk : Fintype.card K ≤ length v n ^ d)
    (hs : Ensemble (2^(v/D)) (fun a => Allowed R H (F a)) M out)
    {w : A → ℝ} (hw : Distribution w) {p : ℝ}
    (hp : ∀ z, R z → (∃! y, H z y) → p ≤ bulk w (fun a => Issues (M a) (out a) (v/95) z)) :
    p ≤ tail v D + 1 / 2^r := by
  obtain ⟨ν,hν,hb⟩ := h.1
  apply le_trans _ (mixed_rate hv hn ht hu hl hk)
  exact hs.worst_case (fun a => hb K (F a)) hν.toDistribution hw
    (fun z hz => hp z (hν.unique z hz).1 (hν.unique z hz).2)

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
